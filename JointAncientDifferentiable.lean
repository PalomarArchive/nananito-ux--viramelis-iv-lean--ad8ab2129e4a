module
public import JointDirectionalBody
public import AncientDirectionalToJoint

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_ancient_family_differentiable (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (Y : ShootingFullParams→ℝ→ℝ) (ρ ε a b β L : ℝ)
    (hρ : 0<ρ) (hε : 0<ε) (hβ : 0<β) (hL : 0≤L)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 F z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY F z.1 z.2.1 z.2.2≤ -β)
    (hY : ∀ p∈Metric.closedBall p0 ρ,(∀ t≤0,Y p t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p∈Metric.closedBall p0 ρ,∀ q∈Metric.closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q) :
    ∀ t<0,DifferentiableAt ℝ (fun p=>Y p t) p0 := by
  let A:=fun t=>jointPartialY F p0 (ε*Real.exp t) (Y p0 t)
  let D:=fun t=>(fderiv ℝ F (p0,ε*Real.exp t,Y p0 t)).comp (ContinuousLinearMap.inl ℝ ShootingFullParams (ℝ×ℝ))
  have hp0 : p0∈closedBall p0 ρ := mem_closedBall_self hρ.le
  have hA : ∀ t<0,A t≤ -β := by
    intro t ht
    have hu : ε*Real.exp t∈Icc 0 ε := ⟨mul_nonneg hε.le (Real.exp_pos _).le,by have hh:=Real.exp_le_one_iff.mpr ht.le; nlinarith⟩
    exact hD (p0,ε*Real.exp t,Y p0 t) ⟨hp0,hu,(hY p0 hp0).1 t ht.le⟩
  have hdir : ∀ h,∃ v : ℝ→ℝ,∃ B≥0,(∀ t<0,|v t|≤B) ∧
      (∀ t<0,HasDerivAt (fun z:ℝ=>Y (p0+z • h) t) (v t) 0) ∧
      ∀ t<0,HasDerivAt v (A t*v t+D t h) t := by
    intro h
    obtain ⟨V,B,hB,hVB,hVL,hVd⟩:=joint_ancient_directional_variation F p0 h Y ρ ε a b β L hρ hε hβ hL hCD hD hY hLip
    refine ⟨V,B,hB,hVB,hVL,?_⟩
    intro t ht
    change HasDerivAt V (jointPartialY F p0 (ε*Real.exp t) (Y p0 t)*V t+(fderiv ℝ F (p0,ε*Real.exp t,Y p0 t)) (h,0,0)) t
    exact hVd t ht
  intro t ht
  obtain ⟨M,hM⟩:=ancient_linear_directional_to_joint Y A D p0 0 β ρ L hβ hρ hL hA hLip hdir t ht
  exact hM.differentiableAt

end
end ViramelisIV
#print axioms ViramelisIV.joint_ancient_family_differentiable
