module
public import Mathlib.Analysis.ODE.Gronwall
public import JointFullShootingField
public import GlobalODE

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_clamp_family_lipschitz (F : ShootingFullParams×(ℝ×ℝ)→(ℝ×ℝ)) (I : ShootingFullParams→(ℝ×ℝ))
    (p0 : ShootingFullParams) (ρ a b T : ℝ)
    (_hρ : 0<ρ) (hab : a≤b) (hT : 0≤T)
    (hCD : ∀ z∈closedBall p0 ρ ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc a b),ContDiffAt ℝ 1 F z)
    (hI : ∀ p∈closedBall p0 ρ,ContDiffAt ℝ 1 I p) :
    ∃ (Y : ShootingFullParams→ℝ→(ℝ×ℝ)) (L : ℝ),0≤L ∧
      (∀ p∈closedBall p0 ρ,Y p 0=I p ∧ ∀ t,HasDerivAt (Y p) (F (p,clampRect a b (Y p t))) t) ∧
      ∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t∈Icc 0 T,dist (Y p t) (Y q t)≤L*dist p q := by
  let S:= Icc (0:ℝ) 1 ×ˢ Icc a b
  let P:=closedBall p0 ρ
  have hc : IsCompact (P ×ˢ S) := (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have hcv : Convex ℝ (P ×ˢ S) := (convex_closedBall _ _).prod ((convex_Icc 0 1).prod (convex_Icc a b))
  have hd : ContDiffOn ℝ 1 F (P ×ˢ S) := fun z hz=>(hCD z hz).contDiffWithinAt
  obtain ⟨K,hK⟩:=hd.exists_lipschitzOnWith (by decide) hcv hc
  obtain ⟨M,hM⟩:=((hc.image_of_continuousOn hd.continuousOn.norm).bddAbove)
  let B:NNReal:=⟨max M 0,le_max_right _ _⟩
  let G:=fun p z=>F (p,clampRect a b z)
  have hG : ∀ p∈P,LipschitzWith K (G p) := by
    intro p hp
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh:=hK.dist_le_mul (p,clampRect a b x) ⟨hp,clampRect_mem a b hab x⟩
      (p,clampRect a b y) ⟨hp,clampRect_mem a b hab y⟩
    change dist (G p x) (G p y)≤(K:ℝ)*max (dist p p) (dist (clampRect a b x) (clampRect a b y)) at hh
    rw [dist_self,max_eq_right dist_nonneg] at hh
    have hclamp := (clampRect_lipschitz a b).dist_le_mul x y
    simp only [NNReal.coe_one,one_mul] at hclamp
    exact hh.trans (mul_le_mul_of_nonneg_left hclamp K.coe_nonneg)
  have hGdiff : ∀ p∈P,∀ q∈P,∀ x,dist (G p x) (G q x)≤(K:ℝ)*dist p q := by
    intro p hp q hq x
    have hh:=hK.dist_le_mul (p,clampRect a b x) ⟨hp,clampRect_mem a b hab x⟩
      (q,clampRect a b x) ⟨hq,clampRect_mem a b hab x⟩
    change dist (G p x) (G q x)≤(K:ℝ)*max (dist p q) (dist (clampRect a b x) (clampRect a b x)) at hh
    simpa only [dist_self,max_eq_left dist_nonneg] using hh
  have hGb : ∀ p∈P,∀ x,‖G p x‖≤(B:ℝ) := by
    intro p hp x
    exact le_trans (hM ⟨(p,clampRect a b x),⟨hp,clampRect_mem a b hab x⟩,rfl⟩) (le_max_left _ _)
  have hex (p : ShootingFullParams) : ∃ Y : ℝ→(ℝ×ℝ),p∈P → Y 0=I p ∧ ∀ t,HasDerivAt Y (G p (Y t)) t := by
    by_cases hp : p∈P
    · obtain ⟨y,hy⟩:=bounded_lipschitz_ode_global (G p) (I p) K B (hG p hp) (hGb p hp)
      exact ⟨y,fun _=>hy⟩
    · exact ⟨fun _=>0,fun h=>False.elim (hp h)⟩
  choose Y hY using hex
  have hi : ContDiffOn ℝ 1 I P := fun p hp=>(hI p hp).contDiffWithinAt
  obtain ⟨K0,hK0⟩:=hi.exists_lipschitzOnWith (by decide) (convex_closedBall _ _) (isCompact_closedBall _ _)
  let L:=gronwallBound K0 K K T
  have hLn : 0≤L := by
    have hh:=gronwallBound_mono (δ:=(K0:ℝ)) (ε:=(K:ℝ)) K0.coe_nonneg K.coe_nonneg K.coe_nonneg hT
    rw [gronwallBound_x0] at hh
    exact le_trans K0.coe_nonneg hh
  refine ⟨Y,L,hLn,hY,?_⟩
  intro p hp q hq t ht
  have hinit : dist (Y p 0) (Y q 0)≤(K0:ℝ)*dist p q := by
    rw [(hY p hp).1,(hY q hq).1]
    exact hK0.dist_le_mul p hp q hq
  have hh:=dist_le_of_approx_trajectories_ODE
    (v:=fun _ z=>G q z) (f:=Y p) (g:=Y q) (f':=fun s=>G p (Y p s)) (g':=fun s=>G q (Y q s))
    (a:=0) (b:=T) (K:=K) (εf:=(K:ℝ)*dist p q) (εg:=0) (δ:=(K0:ℝ)*dist p q)
    (fun _=>hG q hq)
    (fun s hs=>((hY p hp).2 s).continuousAt.continuousWithinAt)
    (fun s hs=>((hY p hp).2 s).hasDerivWithinAt)
    (fun s hs=>hGdiff p hp q hq (Y p s))
    (fun s hs=>((hY q hq).2 s).continuousAt.continuousWithinAt)
    (fun s hs=>((hY q hq).2 s).hasDerivWithinAt)
    (fun s hs=>by simp) hinit t ht
  simp only [add_zero,sub_zero] at hh
  have hm := gronwallBound_mono (mul_nonneg K0.coe_nonneg (show 0≤dist p q from dist_nonneg)) (mul_nonneg K.coe_nonneg (show 0≤dist p q from dist_nonneg)) K.coe_nonneg ht.2
  have he : gronwallBound ((K0:ℝ)*dist p q) (K:ℝ) ((K:ℝ)*dist p q) T=L*dist p q := by
    unfold L gronwallBound
    split_ifs with h
    · ring
    · field_simp [h]
  exact hh.trans (he ▸ hm)

end
end ViramelisIV
#print axioms ViramelisIV.joint_clamp_family_lipschitz
