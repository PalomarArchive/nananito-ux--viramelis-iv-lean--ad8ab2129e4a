module
public import JointAncientC1

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem joint_ancient_uniform_continuousAt {E : Type*} [PseudoMetricSpace E]
    (Y : ShootingFullParams→ℝ→E) (p0 p : ShootingFullParams) (ρ L t0 : ℝ)
    (hp : p∈ball p0 ρ) (hL : 0≤L) (ht0 : t0<0)
    (hY : ContinuousAt (Y p) t0)
    (hLip : ∀ q∈ball p0 ρ,∀ t<0,dist (Y q t) (Y p t)≤L*dist q p) :
    ContinuousAt (fun z:ShootingFullParams×ℝ=>Y z.1 z.2) (p,t0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨δ,hδ,hδB⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hY.tendsto (e/2) (by positivity))
  let r:=min δ (min (ρ-dist p p0) (min (-t0/2) (e/(2*(L+1)))))
  have hr : 0<r := lt_min hδ (lt_min (sub_pos.mpr (mem_ball.mp hp)) (lt_min (by linarith) (div_pos he (by linarith))))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r,hr,?_⟩
  intro z hz
  change max (dist z.1 p) (dist z.2 t0)<r at hz
  rw [max_lt_iff] at hz
  have hpρ : z.1∈ball p0 ρ := by
    apply mem_ball.mpr
    have hh := dist_triangle z.1 p p0
    have hsmall:=lt_of_lt_of_le hz.1 (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  have htD : dist z.2 t0<δ := lt_of_lt_of_le hz.2 (min_le_left _ _)
  have htneg : z.2<0 := by
    have hh := lt_of_lt_of_le hz.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).2]
  have hsmall : L*dist z.1 p<e/2 := by
    have hh := lt_of_lt_of_le hz.1 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hh' := (lt_div_iff₀ (show 0<2*(L+1) by linarith)).mp hh
    nlinarith [dist_nonneg (x:=z.1) (y:=p)]
  exact lt_of_le_of_lt (dist_triangle (Y z.1 z.2) (Y p z.2) (Y p t0)) (by linarith [hLip z.1 hpρ z.2 htneg,hδB htD])

end
end ViramelisIV
#print axioms ViramelisIV.joint_ancient_uniform_continuousAt
