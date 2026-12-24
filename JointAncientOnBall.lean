module
public import JointAncientDifferentiable

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_parameter_box_recenter (p0 p : ShootingFullParams) (ρ ε a b : ℝ)
    (hp : p∈ball p0 ρ) :
    ∃ r>0, closedBall p r⊆closedBall p0 ρ ∧ jointParameterBox p r ε a b⊆jointParameterBox p0 ρ ε a b := by
  let r:=ρ-dist p p0
  have hr : 0<r := sub_pos.mpr (mem_ball.mp hp)
  have hc : closedBall p r⊆closedBall p0 ρ := by
    intro q hq
    apply mem_closedBall.mpr
    have hh := dist_triangle q p p0
    have hq' := mem_closedBall.mp hq
    unfold r at hq'
    linarith
  exact ⟨r,hr,hc,fun z hz=>⟨hc hz.1,hz.2⟩⟩

theorem joint_ancient_variations_on_ball (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (Y : ShootingFullParams→ℝ→ℝ) (ρ ε a b β L : ℝ)
    (hε : 0<ε) (hβ : 0<β) (hL : 0≤L)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 F z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY F z.1 z.2.1 z.2.2≤ -β)
    (hY : ∀ p∈closedBall p0 ρ,(∀ t≤0,Y p t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q) :
    ∀ p∈ball p0 ρ,∀ h,∃ V : ℝ→ℝ,∃ B≥0,(∀ t<0,|V t|≤B) ∧
      (∀ t<0,HasDerivAt (fun z:ℝ=>Y (p+z • h) t) (V t) 0) ∧
      ∀ t<0,HasDerivAt V
        (jointPartialY F p (ε*Real.exp t) (Y p t)*V t+(fderiv ℝ F (p,ε*Real.exp t,Y p t)) (h,0,0)) t := by
  intro p hp h
  obtain ⟨r,hr,hc,hbox⟩:=joint_parameter_box_recenter p0 p ρ ε a b hp
  exact joint_ancient_directional_variation F p h Y r ε a b β L hr hε hβ hL
    (fun z hz=>hCD z (hbox hz)) (fun z hz=>hD z (hbox hz))
    (fun q hq=>hY q (hc hq)) (fun q hq v hv=>hLip q (hc hq) v (hc hv))

theorem joint_ancient_differentiable_on_ball (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (Y : ShootingFullParams→ℝ→ℝ) (ρ ε a b β L : ℝ)
    (hε : 0<ε) (hβ : 0<β) (hL : 0≤L)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 F z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY F z.1 z.2.1 z.2.2≤ -β)
    (hY : ∀ p∈closedBall p0 ρ,(∀ t≤0,Y p t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q) :
    ∀ p∈ball p0 ρ,∀ t<0,DifferentiableAt ℝ (fun p=>Y p t) p := by
  intro p hp t ht
  obtain ⟨r,hr,hc,hbox⟩:=joint_parameter_box_recenter p0 p ρ ε a b hp
  exact joint_ancient_family_differentiable F p Y r ε a b β L hr hε hβ hL
    (fun z hz=>hCD z (hbox hz)) (fun z hz=>hD z (hbox hz))
    (fun q hq=>hY q (hc hq)) (fun q hq v hv=>hLip q (hc hq) v (hc hv)) t ht

end
end ViramelisIV
#print axioms ViramelisIV.joint_parameter_box_recenter
#print axioms ViramelisIV.joint_ancient_variations_on_ball
#print axioms ViramelisIV.joint_ancient_differentiable_on_ball
