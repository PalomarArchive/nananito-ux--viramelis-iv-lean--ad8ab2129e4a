module
public import ScalarDissipativeShift
public import JointAncientCompactFamily

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 1000000

theorem joint_box_derivative_lower_nat_bound (F : ShootingFullParams×ℝ×ℝ→ℝ)
    (p0 : ShootingFullParams) (ρ ε a b β : ℝ)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 F z) :
    ∃ n:ℕ, β≤(n:ℝ)+1 ∧ ∀ z∈jointParameterBox p0 ρ ε a b,
      -((n:ℝ)+1)≤jointPartialY F z.1 z.2.1 z.2.2 := by
  let S:=jointParameterBox p0 ρ ε a b
  let G:=fun z:ShootingFullParams×ℝ×ℝ=>jointPartialY F z.1 z.2.1 z.2.2
  have hc : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have hC : ContinuousOn G S := by
    intro z hz
    exact (joint_height_partial_continuousAt F z.1 z.2.1 z.2.2 (hCD z hz)).continuousWithinAt
  obtain ⟨A,hA⟩:=(hc.image_of_continuousOn hC).bddBelow
  obtain ⟨n,hn⟩:=exists_nat_gt (max β (-A))
  refine ⟨n,by linarith [le_max_left β (-A)],?_⟩
  intro z hz
  have hh:=hA ⟨z,hz,rfl⟩
  dsimp [G] at hh
  linarith [le_max_right β (-A)]

theorem saddle_function_box_mem_nhds (Y : C(SmoothUnitInterval,ℝ)) (a b δ : ℝ)
    (hδ : 0<δ) (hY : ∀ t:SmoothUnitInterval,Y t∈Icc (a+δ) (b-δ)) :
    saddleFunctionBox a b∈𝓝 Y := by
  apply mem_of_superset (Metric.ball_mem_nhds Y hδ)
  intro W hW t
  have hh:=mem_ball.mp hW
  rw [dist_eq_norm] at hh
  have ht := (W-Y).norm_coe_le_norm t
  change ‖W t-Y t‖≤‖W-Y‖ at ht
  rw [Real.norm_eq_abs] at ht
  have h := abs_lt.mp (lt_of_le_of_lt ht hh)
  exact ⟨by linarith [(hY t).1],by linarith [(hY t).2]⟩

theorem saddle_shifted_field_box_lipschitz (p0 p : ShootingFullParams) (ρ ε a b β : ℝ)
    (u : C(SmoothUnitInterval,ℝ)) (n : ℕ)
    (hp : p∈closedBall p0 ρ) (hu : ∀ t:SmoothUnitInterval,u t∈Icc 0 ε)
    (hβn : β≤(n:ℝ)+1)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 jointSaddleField z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY jointSaddleField z.1 z.2.1 z.2.2≤ -β)
    (hDlow : ∀ z∈jointParameterBox p0 ρ ε a b,-((n:ℝ)+1)≤jointPartialY jointSaddleField z.1 z.2.1 z.2.2) :
    ∀ t:SmoothUnitInterval,LipschitzOnWith ⟨(n:ℝ)+1-β,sub_nonneg.mpr hβn⟩
      (fun y=>jointSaddleField (p,u t,y)+((n:ℝ)+1)*y) (Icc a b) := by
  intro t
  let f : ℝ→ℝ := fun y=>jointSaddleField (p,u t,y)
  let D : ℝ→ℝ := fun y=>jointPartialY jointSaddleField p (u t) y
  have hd (y:ℝ) (hy:y∈Icc a b) : HasDerivAt f (D y) y := by
    have hb : (p,u t,y)∈jointParameterBox p0 ρ ε a b := ⟨hp,hu t,hy⟩
    exact joint_height_derivative jointSaddleField p (u t) y (hCD (p,u t,y) hb)
  have hbound (y:ℝ) (hy:y∈Icc a b) : -((n:ℝ)+1)≤D y ∧ D y≤ -β := by
    have hb : (p,u t,y)∈jointParameterBox p0 ρ ε a b := ⟨hp,hu t,hy⟩
    exact ⟨hDlow (p,u t,y) hb,hD (p,u t,y) hb⟩
  exact scalar_dissipative_shift_lipschitz f D a b ((n:ℝ)+1) β hβn hd hbound

end
end ViramelisIV
#print axioms ViramelisIV.joint_box_derivative_lower_nat_bound
#print axioms ViramelisIV.saddle_function_box_mem_nhds
#print axioms ViramelisIV.saddle_shifted_field_box_lipschitz
