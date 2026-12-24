module
public import AncientCompactification

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem shift_time_tendsto_atBot (S : ℝ) : Tendsto (fun t:ℝ=>t+S) atBot atBot := by
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [eventually_le_atBot (b-S)] with t ht
  linarith

def jointAncientCompactMap (p0 : ShootingFullParams) (ρ S : ℝ)
    (Y : ShootingFullParams→ℝ→ℝ) (Z : ShootingFullParams→ℝ)
    (hS : S≤0)
    (hYc : ∀ p∈closedBall p0 ρ,∀ t<0,ContinuousAt (Y p) t)
    (hlim : ∀ p∈closedBall p0 ρ,Tendsto (Y p) atBot (𝓝 (Z p))) (p : ShootingFullParams) :
    C(SmoothUnitInterval,ℝ) := by
  classical
  exact if hp:p∈closedBall p0 ρ then
    ancientCompactMap (fun t=>Y p (t+S)) (Z p)
      (fun t ht=>(hYc p hp (t+S) (by linarith)).comp' (f:=fun v:ℝ=>v+S) (continuousAt_id.add continuousAt_const))
      ((hlim p hp).comp (shift_time_tendsto_atBot S))
  else 0

theorem joint_ancient_compact_eval (p0 : ShootingFullParams) (ρ S : ℝ)
    (Y : ShootingFullParams→ℝ→ℝ) (Z : ShootingFullParams→ℝ)
    (hS : S≤0)
    (hYc : ∀ p∈closedBall p0 ρ,∀ t<0,ContinuousAt (Y p) t)
    (hlim : ∀ p∈closedBall p0 ρ,Tendsto (Y p) atBot (𝓝 (Z p)))
    (p : ShootingFullParams) (hp : p∈closedBall p0 ρ) (v : SmoothUnitInterval) :
    jointAncientCompactMap p0 ρ S Y Z hS hYc hlim p v=
      ancientCompactify (fun t=>Y p (t+S)) (Z p) v := by
  unfold jointAncientCompactMap
  rw [dite_eq_left hp]
  rfl

theorem joint_ancient_compact_lipschitz (p0 : ShootingFullParams) (ρ S : ℝ)
    (Y : ShootingFullParams→ℝ→ℝ) (Z : ShootingFullParams→ℝ)
    (hS : S≤0)
    (hYc : ∀ p∈closedBall p0 ρ,∀ t<0,ContinuousAt (Y p) t)
    (hlim : ∀ p∈closedBall p0 ρ,Tendsto (Y p) atBot (𝓝 (Z p)))
    (L:ℝ≥0)
    (hLip : ∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q) :
    LipschitzOnWith L (jointAncientCompactMap p0 ρ S Y Z hS hYc hlim) (closedBall p0 ρ) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖jointAncientCompactMap p0 ρ S Y Z hS hYc hlim p t-
    jointAncientCompactMap p0 ρ S Y Z hS hYc hlim q t‖≤_
  rw [joint_ancient_compact_eval p0 ρ S Y Z hS hYc hlim p hp,
      joint_ancient_compact_eval p0 ρ S Y Z hS hYc hlim q hq,Real.norm_eq_abs]
  exact ancient_compactify_dist_bound (fun t=>Y p (t+S)) (fun t=>Y q (t+S)) (Z p) (Z q) _
    ((hlim p hp).comp (shift_time_tendsto_atBot S)) ((hlim q hq).comp (shift_time_tendsto_atBot S))
    (fun t ht=>hLip p hp q hq (t+S) (by linarith)) t t.2

theorem joint_ancient_compact_in_box (p0 : ShootingFullParams) (ρ S : ℝ)
    (Y : ShootingFullParams→ℝ→ℝ) (Z : ShootingFullParams→ℝ)
    (hS : S≤0)
    (hYc : ∀ p∈closedBall p0 ρ,∀ t<0,ContinuousAt (Y p) t)
    (hlim : ∀ p∈closedBall p0 ρ,Tendsto (Y p) atBot (𝓝 (Z p)))
    (a b : ℝ) (p : ShootingFullParams) (hp : p∈closedBall p0 ρ)
    (hY : ∀ t<0,Y p t∈Icc a b) (hZ : Z p∈Icc a b) :
    ∀ v:SmoothUnitInterval,jointAncientCompactMap p0 ρ S Y Z hS hYc hlim p v∈Icc a b := by
  intro v
  rw [joint_ancient_compact_eval p0 ρ S Y Z hS hYc hlim p hp]
  exact ancient_compactify_box _ _ a b (fun t ht=>hY (t+S) (by linarith)) hZ v v.2

end
end ViramelisIV
#print axioms ViramelisIV.shift_time_tendsto_atBot
#print axioms ViramelisIV.joint_ancient_compact_eval
#print axioms ViramelisIV.joint_ancient_compact_lipschitz
#print axioms ViramelisIV.joint_ancient_compact_in_box
