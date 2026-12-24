module
public import JointFDerivBounds

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_ancient_variation_fderiv (Y : ShootingFullParams→ℝ→ℝ) (p h : ShootingFullParams) (t v : ℝ)
    (hD : DifferentiableAt ℝ (fun p=>Y p t) p)
    (hv : HasDerivAt (fun z:ℝ=>Y (p+z • h) t) v 0) :
    v=(fderiv ℝ (fun p=>Y p t) p) h := by
  have hh : HasDerivAt (fun z:ℝ=>p+z • h) h 0 := by
    convert ((hasDerivAt_id (0:ℝ)).smul_const h).const_add p using 1 <;> simp [id_eq]
  have hp : p+(0:ℝ) • h=p := by simp
  have hf : HasFDerivAt (fun p=>Y p t) (fderiv ℝ (fun p=>Y p t) p) (p+(0:ℝ) • h) := by
    rw [hp]
    exact hD.hasFDerivAt
  have hc := hf.comp_hasDerivAt 0 hh
  exact hv.unique hc

theorem joint_ancient_fderiv_lipschitz (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (Y : ShootingFullParams→ℝ→ℝ) (ρ ε a b β L : ℝ)
    (hε : 0<ε) (hβ : 0<β) (hL : 0≤L)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 2 F z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY F z.1 z.2.1 z.2.2≤ -β)
    (hY : ∀ p∈closedBall p0 ρ,(∀ t≤0,Y p t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q) :
    ∃ C≥0,∀ t<0,∀ p∈ball p0 ρ,∀ q∈ball p0 ρ,
      ‖fderiv ℝ (fun p=>Y p t) p-fderiv ℝ (fun p=>Y p t) q‖≤C*dist p q := by
  obtain ⟨B,hB,K,hBd,hK⟩:=joint_fderiv_box_bounds F p0 ρ ε a b hCD
  let M:=(K:ℝ)*(L+1)
  have hM : 0≤M := by unfold M; positivity
  let C:=M*(B/β+1)/β
  have hC : 0≤C := by unfold C; positivity
  have hCD1 : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 F z :=
    fun z hz=>(hCD z hz).of_le (by norm_num)
  have hDiff:=joint_ancient_differentiable_on_ball F p0 Y ρ ε a b β L hε hβ hL hCD1 hD hY hLip
  have hVar:=joint_ancient_variations_on_ball F p0 Y ρ ε a b β L hε hβ hL hCD1 hD hY hLip
  refine ⟨C,hC,?_⟩
  intro t ht p hp q hq
  have hp' : p∈closedBall p0 ρ := ball_subset_closedBall hp
  have hq' : q∈closedBall p0 ρ := ball_subset_closedBall hq
  let z:=fun p t=>(p,ε*Real.exp t,Y p t)
  have hz (x : ShootingFullParams) (hx : x∈closedBall p0 ρ) (s : ℝ) (hs : s<0) :
      z x s∈jointParameterBox p0 ρ ε a b := by
    have hu : ε*Real.exp s∈Icc 0 ε := ⟨mul_nonneg hε.le (Real.exp_pos _).le,by have hh:=Real.exp_le_one_iff.mpr hs.le; nlinarith⟩
    exact ⟨hx,hu,(hY x hx).1 s hs.le⟩
  have hco : ∀ s<0,‖fderiv ℝ F (z p s)-fderiv ℝ F (z q s)‖≤M*dist p q := by
    intro s hs
    exact joint_fderiv_along_family_bound F p q (ε*Real.exp s) (Y p s) (Y q s) L K _ hL (hz p hp' s hs) (hz q hq' s hs) (hLip p hp' q hq' s hs) hK
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC dist_nonneg)
  intro h
  obtain ⟨V,U,hU,hVU,hVL,hVd⟩:=hVar p hp h
  obtain ⟨W,N,hN,hWN,hWL,hWd⟩:=hVar q hq h
  let A:=fun x s=>jointPartialY F x (ε*Real.exp s) (Y x s)
  let D:=fun x s=>(fderiv ℝ F (z x s)) (h,0,0)
  have hAp : ∀ s<0,A p s≤ -β := fun s hs=>hD (z p s) (hz p hp' s hs)
  have hAq : ∀ s<0,A q s≤ -β := fun s hs=>hD (z q s) (hz q hq' s hs)
  have hDq : ∀ s<0,|D q s|≤B*‖h‖ := fun s hs=>joint_fderiv_apply_bound F (z q s) h B (hBd (z q s) (hz q hq' s hs))
  have hWbd : ∀ s<0,|W s|≤(B*‖h‖)/β :=
    ancient_linear_forcing_bound (A q) (D q) W 0 β N (B*‖h‖) hβ hN (by positivity) hAq hDq hWN hWd
  have hAd : ∀ s<0,|A p s-A q s|≤M*dist p q :=
    fun s hs=>joint_fderiv_height_difference_bound F (z p s) (z q s) _ (hco s hs)
  have hDd : ∀ s<0,|D p s-D q s|≤(M*dist p q)*‖h‖ :=
    fun s hs=>joint_fderiv_difference_apply_bound F (z p s) (z q s) h _ (hco s hs)
  have hh:=ancient_linear_stability (A p) (A q) (D p) (D q) V W 0 β U ((B*‖h‖)/β) (M*dist p q)
    ((M*dist p q)*‖h‖) hβ hU (by positivity) (by positivity) (by positivity) hAp hAd hDd hVU hWbd hVd hWd t ht
  have hVeq:=joint_ancient_variation_fderiv Y p h t (V t) (hDiff p hp t ht) (hVL t ht)
  have hWeq:=joint_ancient_variation_fderiv Y q h t (W t) (hDiff q hq t ht) (hWL t ht)
  rw [hVeq,hWeq] at hh
  rw [sub_apply,Real.norm_eq_abs]
  calc _ ≤ _ := hh
       _ = (C*dist p q)*‖h‖ := by unfold C; ring

end
end ViramelisIV
#print axioms ViramelisIV.joint_ancient_variation_fderiv
#print axioms ViramelisIV.joint_ancient_fderiv_lipschitz
