module
public import Mathlib.Analysis.ODE.Gronwall
public import JointFiniteOnBall

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_finite_fderiv_bounds (F : ShootingFullParams×(ℝ×ℝ)→(ℝ×ℝ)) (p0 : ShootingFullParams) (ρ : ℝ) (S : Set (ℝ×ℝ))
    (hS : IsCompact S) (hcv : Convex ℝ S)
    (hCD : ∀ z∈closedBall p0 ρ ×ˢ S,ContDiffAt ℝ 2 F z) :
    ∃ B≥0,∃ K : NNReal,(∀ z∈closedBall p0 ρ ×ˢ S,‖fderiv ℝ F z‖≤B) ∧
       LipschitzOnWith K (fderiv ℝ F) (closedBall p0 ρ ×ˢ S) := by
  let C:=closedBall p0 ρ ×ˢ S
  have hc : IsCompact C := (isCompact_closedBall _ _).prod hS
  have hcv' : Convex ℝ C := (convex_closedBall _ _).prod hcv
  have hd : ContDiffOn ℝ 1 (fderiv ℝ F) C := fun z hz=>((hCD z hz).fderiv_right (m:=1) (by norm_num)).contDiffWithinAt
  obtain ⟨K,hK⟩:=hd.exists_lipschitzOnWith (by decide) hcv' hc
  obtain ⟨B,hB⟩:=(hc.image_of_continuousOn hd.continuousOn.norm).bddAbove
  exact ⟨max B 0,le_max_right _ _,K,fun z hz=>le_trans (hB ⟨z,hz,rfl⟩) (le_max_left _ _),hK⟩

theorem joint_finite_initial_fderiv_eq (I : ShootingFullParams→(ℝ×ℝ)) (Y : ShootingFullParams→ℝ→(ℝ×ℝ))
    (p0 p : ShootingFullParams) (ρ : ℝ) (hp : p∈ball p0 ρ)
    (hI : ∀ q∈closedBall p0 ρ,Y q 0=I q) (hD : DifferentiableAt ℝ I p) :
    HasFDerivAt (fun q=>Y q 0) (fderiv ℝ I p) p := by
  apply hD.hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hp] with q hq
  exact hI q (ball_subset_closedBall hq)

theorem joint_finite_fderiv_lipschitz (F : ShootingFullParams×(ℝ×ℝ)→(ℝ×ℝ)) (I : ShootingFullParams→(ℝ×ℝ))
    (p0 : ShootingFullParams) (Y : ShootingFullParams→ℝ→(ℝ×ℝ)) (S : Set (ℝ×ℝ)) (ρ T L : ℝ)
    (hS : IsCompact S) (hcv : Convex ℝ S) (hT : 0<T) (hL : 0≤L)
    (hCD : ∀ z∈closedBall p0 ρ ×ˢ S,ContDiffAt ℝ 2 F z)
    (hY : ∀ q∈closedBall p0 ρ,∀ t∈Icc 0 T,Y q t∈S ∧ HasDerivAt (Y q) (F (q,Y q t)) t)
    (hLip : ∀ q∈closedBall p0 ρ,∀ v∈closedBall p0 ρ,∀ t∈Icc 0 T,‖Y q t-Y v t‖≤L*dist q v)
    (hI : ∀ p∈closedBall p0 ρ,ContDiffAt ℝ 2 I p)
    (hIeq : ∀ p∈closedBall p0 ρ,Y p 0=I p) :
    ∃ C≥0,∀ t∈Icc 0 T,∀ p∈ball p0 ρ,∀ q∈ball p0 ρ,
      ‖fderiv ℝ (fun p=>Y p t) p-fderiv ℝ (fun p=>Y p t) q‖≤C*dist p q := by
  obtain ⟨B,hB,K,hBd,hK⟩:=joint_finite_fderiv_bounds F p0 ρ S hS hcv hCD
  let B0 : NNReal:=⟨B,hB⟩
  have hi : ContDiffOn ℝ 1 (fderiv ℝ I) (closedBall p0 ρ) := fun p hp=>((hI p hp).fderiv_right (m:=1) (by norm_num)).contDiffWithinAt
  obtain ⟨K0,hK0⟩:=hi.exists_lipschitzOnWith (by decide) (convex_closedBall _ _) (isCompact_closedBall _ _)
  let M:=(K:ℝ)*(L+1)^2
  have hM : 0≤M := by unfold M; positivity
  let C:=gronwallBound (K0:ℝ) B M T
  have hC : 0≤C := by
    have hh:=gronwallBound_mono (δ:=(K0:ℝ)) (ε:=M) K0.coe_nonneg hM hB hT.le
    rw [gronwallBound_x0] at hh
    exact le_trans K0.coe_nonneg hh
  have hCD1 : ∀ z∈closedBall p0 ρ ×ˢ S,ContDiffAt ℝ 1 F z := fun z hz=>(hCD z hz).of_le (by norm_num)
  have h0 (p : ShootingFullParams) (hp : p∈ball p0 ρ) := joint_finite_initial_fderiv_eq I Y p0 p ρ hp hIeq
    ((hI p (ball_subset_closedBall hp)).differentiableAt (by norm_num))
  obtain ⟨hDiff,hVar⟩:=joint_finite_variations_on_ball F p0 Y S ρ T L hS hcv hT hL hCD1 hY hLip
    (fun p hp=>(h0 p hp).differentiableAt)
  let L0 : NNReal:=⟨L,hL⟩
  have hYL (t : ℝ) (ht : t∈Icc 0 T) : LipschitzOnWith L0 (fun p=>Y p t) (closedBall p0 ρ) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [dist_eq_norm]
    exact hLip p hp q hq t ht
  have hYB (p : ShootingFullParams) (hp : p∈ball p0 ρ) (t : ℝ) (ht : t∈Icc 0 T) :
      ‖fderiv ℝ (fun p=>Y p t) p‖≤L :=
    norm_fderiv_le_of_lipschitzOn ℝ (mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall) (hYL t ht)
  refine ⟨C,hC,?_⟩
  intro t ht p hp q hq
  have hp' : p∈closedBall p0 ρ := ball_subset_closedBall hp
  have hq' : q∈closedBall p0 ρ := ball_subset_closedBall hq
  let J:=fun p t=>fderiv ℝ F (p,Y p t)
  have hJ (s : ℝ) (hs : s∈Icc 0 T) : ‖J p s-J q s‖≤(K:ℝ)*(L+1)*dist p q := by
    have hh:=hK.dist_le_mul (p,Y p s) ⟨hp',(hY p hp' s hs).1⟩ (q,Y q s) ⟨hq',(hY q hq' s hs).1⟩
    rw [dist_eq_norm] at hh
    change _≤(K:ℝ)*max (dist p q) (dist (Y p s) (Y q s)) at hh
    have hmax : max (dist p q) (dist (Y p s) (Y q s))≤(L+1)*dist p q := by
      apply max_le
      · nlinarith [mul_nonneg hL (show 0≤dist p q from dist_nonneg)]
      · rw [dist_eq_norm]; exact (hLip p hp' q hq' s hs).trans (by nlinarith [show 0≤dist p q from dist_nonneg])
    exact hh.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmax K.coe_nonneg)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC dist_nonneg)
  intro h
  obtain ⟨V,hV0,hVc,hVe,hVd⟩:=hVar p hp h
  obtain ⟨W,hW0,hWc,hWe,hWd⟩:=hVar q hq h
  let G:=fun s z=>if s∈Icc 0 T then J p s (h,z) else 0
  have hGlip : ∀ s,LipschitzWith B0 (G s) := by
    intro s
    by_cases hs : s∈Icc 0 T
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [G,ite_eq_left hs,dist_eq_norm,←map_sub]
      have hh := (J p s).le_opNorm ((h,x)-(h,y))
      rw [show (h,x)-(h,y)=((0:ShootingFullParams),x-y) by simp,show ‖((0:ShootingFullParams),x-y)‖=‖x-y‖ by simp [Prod.norm_def]] at hh
      rw [show (h,x)-(h,y)=((0:ShootingFullParams),x-y) by simp]
      exact hh.trans (mul_le_mul_of_nonneg_right (hBd (p,Y p s) ⟨hp',(hY p hp' s hs).1⟩) (norm_nonneg _))
    · have he : G s=(fun _ : ℝ×ℝ=>0) := by funext z; unfold G; rw [ite_eq_right hs]
      rw [he]; exact LipschitzWith.of_dist_le_mul (by intro x y; rw [dist_self]; exact mul_nonneg B0.coe_nonneg dist_nonneg)
  have hWbd (s : ℝ) (hs : s∈Icc 0 T) : ‖W s‖≤L*‖h‖ := by
    rw [hWe s hs]
    exact ((fderiv ℝ (fun p=>Y p s) q).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hYB q hq s hs) (norm_nonneg _))
  have hWerr (s : ℝ) (hs : s∈Ioo 0 T) : dist (J q s (h,W s)) (G s (W s))≤(M*dist p q)*‖h‖ := by
    have hs' := Ioo_subset_Icc_self hs
    unfold G
    rw [dist_comm,ite_eq_left hs',dist_eq_norm,←sub_apply]
    have hn : ‖(h,W s)‖≤(L+1)*‖h‖ := by
      change max ‖h‖ ‖W s‖≤(L+1)*‖h‖
      apply max_le
      · nlinarith [mul_nonneg hL (norm_nonneg h)]
      · exact (hWbd s hs').trans (by nlinarith [norm_nonneg h])
    calc _ ≤ ‖J p s-J q s‖*‖(h,W s)‖ := (J p s-J q s).le_opNorm _
         _ ≤ ((K:ℝ)*(L+1)*dist p q)*((L+1)*‖h‖) :=
           mul_le_mul (hJ s hs') hn (norm_nonneg _) (by positivity)
         _ = _ := by unfold M; ring
  have hh:=finite_variation_interior_gronwall G B0 V W (fun s=>J p s (h,V s)) (fun s=>J q s (h,W s)) T 0 ((M*dist p q)*‖h‖)
    hT hGlip hVc hWc hVd hWd (fun s hs=>by unfold G; rw [ite_eq_left (Ioo_subset_Icc_self hs),dist_self]) hWerr t ht
  have hinit : dist (V 0) (W 0)≤((K0:ℝ)*dist p q)*‖h‖ := by
    rw [hV0,hW0,(h0 p hp).fderiv,(h0 q hq).fderiv,dist_eq_norm,←sub_apply]
    have h := hK0.dist_le_mul p hp' q hq'
    rw [dist_eq_norm] at h
    exact ((fderiv ℝ I p-fderiv ℝ I q).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hbound1 : gronwallBound (dist (V 0) (W 0)) B (0+(M*dist p q)*‖h‖) t≤
      gronwallBound (((K0:ℝ)*dist p q)*‖h‖) B ((M*dist p q)*‖h‖) t := by
    unfold gronwallBound
    rw [zero_add]
    split_ifs with h
    · linarith
    · have hhh := mul_le_mul_of_nonneg_right hinit (Real.exp_pos (B*t)).le
      linarith
  have hbound2 := gronwallBound_mono (mul_nonneg (mul_nonneg K0.coe_nonneg (show 0≤dist p q from dist_nonneg)) (norm_nonneg h))
    (mul_nonneg (mul_nonneg hM (show 0≤dist p q from dist_nonneg)) (norm_nonneg h)) hB ht.2
  have hbound := hbound1.trans hbound2
  have he : gronwallBound (((K0:ℝ)*dist p q)*‖h‖) B ((M*dist p q)*‖h‖) T=(C*dist p q)*‖h‖ := by
    unfold C gronwallBound
    split_ifs with h
    · ring
    · field_simp [h]
  rw [hVe t ht,hWe t ht,dist_eq_norm,←sub_apply] at hh
  exact hh.trans (he ▸ hbound)

end
end ViramelisIV
#print axioms ViramelisIV.joint_finite_fderiv_bounds
#print axioms ViramelisIV.joint_finite_initial_fderiv_eq
#print axioms ViramelisIV.joint_finite_fderiv_lipschitz
