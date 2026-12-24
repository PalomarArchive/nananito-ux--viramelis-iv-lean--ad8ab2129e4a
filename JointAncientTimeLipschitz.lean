module
public import JointAncientFDerivTime

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem joint_ancient_time_lipschitz (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (Y : ShootingFullParams→ℝ→ℝ) (ρ ε a b : ℝ)
    (hε : 0<ε)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContinuousAt F z)
    (hY : ∀ p∈closedBall p0 ρ,(∀ t≤0,Y p t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t) :
    ∃ B≥0,∀ p∈closedBall p0 ρ,∀ s<0,∀ t<0,|Y p s-Y p t|≤B*|s-t| := by
  let S:=jointParameterBox p0 ρ ε a b
  have hc : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have hC : ContinuousOn (fun z=>|F z|) S := fun z hz=>(hCD z hz).abs.continuousWithinAt
  obtain ⟨B,hB⟩:=(hc.image_of_continuousOn hC).bddAbove
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro p hp s hs t ht
  have hb : ∀ u<0,‖deriv (Y p) u‖≤max B 0 := by
    intro u hu
    have hu' : ε*Real.exp u∈Icc 0 ε := ⟨mul_nonneg hε.le (Real.exp_pos _).le,by have hh:=Real.exp_le_one_iff.mpr hu.le; nlinarith⟩
    rw [((hY p hp).2 u hu).deriv,Real.norm_eq_abs]
    exact le_trans (hB ⟨(p,ε*Real.exp u,Y p u),⟨hp,hu',(hY p hp).1 u hu.le⟩,rfl⟩) (le_max_left _ _)
  have hh:=(convex_Iio (0:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=Y p) (fun u hu=>((hY p hp).2 u hu).differentiableAt) hb ht hs
  simpa only [Real.norm_eq_abs] using hh

theorem joint_ancient_local_product_lipschitz (Y : ShootingFullParams→ℝ→ℝ) (p0 p : ShootingFullParams) (ρ L B t0 : ℝ)
    (hp : p∈ball p0 ρ) (ht0 : t0<0) (hL : 0≤L) (hB : 0≤B)
    (hLip : ∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q)
    (hTime : ∀ p∈closedBall p0 ρ,∀ s<0,∀ t<0,|Y p s-Y p t|≤B*|s-t|) :
    ∃ r>0,∀ x∈closedBall (p,t0) r,∀ y∈closedBall (p,t0) r,
      |Y x.1 x.2-Y y.1 y.2|≤(L+B)*dist x y := by
  let r:=min ((ρ-dist p p0)/2) (-t0/2)
  have hr : 0<r := lt_min (div_pos (sub_pos.mpr (mem_ball.mp hp)) (by norm_num)) (by linarith)
  have hmem (z : ShootingFullParams×ℝ) (hz : z∈closedBall (p,t0) r) : z.1∈closedBall p0 ρ ∧ z.2<0 := by
    have hh:=mem_closedBall.mp hz
    change max (dist z.1 p) (dist z.2 t0)≤r at hh
    rw [max_le_iff,Real.dist_eq] at hh
    refine ⟨mem_closedBall.mpr ?_,?_⟩
    · have h1:=dist_triangle z.1 p p0
      have h2:=le_trans hh.1 (min_le_left ((ρ-dist p p0)/2) (-t0/2))
      linarith [mem_ball.mp hp]
    · have h2:=le_trans hh.2 (min_le_right ((ρ-dist p p0)/2) (-t0/2))
      linarith [(abs_le.mp h2).2]
  refine ⟨r,hr,?_⟩
  intro x hx y hy
  have hxp:=hmem x hx
  have hyp:=hmem y hy
  have h1:=hLip x.1 hxp.1 y.1 hyp.1 x.2 hxp.2
  have h2:=hTime y.1 hyp.1 x.2 hxp.2 y.2 hyp.2
  have hh:=abs_add_le (Y x.1 x.2-Y y.1 x.2) (Y y.1 x.2-Y y.1 y.2)
  rw [show (Y x.1 x.2-Y y.1 x.2)+(Y y.1 x.2-Y y.1 y.2)=Y x.1 x.2-Y y.1 y.2 by ring] at hh
  have ha : dist x.1 y.1≤dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hb : |x.2-y.2|≤dist x y := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_right _ _
  nlinarith only [hh,h1,h2,mul_le_mul_of_nonneg_left ha hL,mul_le_mul_of_nonneg_left hb hB]

end
end ViramelisIV
#print axioms ViramelisIV.joint_ancient_time_lipschitz
#print axioms ViramelisIV.joint_ancient_local_product_lipschitz
