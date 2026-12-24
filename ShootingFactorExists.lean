module
public import ShootingConnectionExistence

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_integrating_factor_exists (m : ℝ→ℝ) (a n b k : ℝ)
    (hb : 0<b) (hk : k<shootingK0 b)
    (ha : 0<a) (_han : a≤n) (hnb : n<b)
    (hcm : Continuous m) (hm : ∀ t≥0,m t∈Icc a n) :
    ∃ E : ℝ→ℝ, E 0=1 ∧ (∀ t,0<E t) ∧
      (∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t) ∧
      Tendsto E atTop (𝓝 0) := by
  let q:=fun t=>m (max t 0)
  have hcq : Continuous q := hcm.comp (continuous_id.max continuous_const)
  have hq : ∀ t,q t∈Icc a n := fun t=>hm _ (le_max_right _ _)
  let f:=fun t=>shootingSlope b k (q t)
  have hcf : Continuous f := by
    unfold f shootingSlope
    exact (continuous_const : Continuous (fun _ : ℝ=>(1/(2*b)-k)*b)).div
      ((continuous_const.sub hcq).pow 2) (fun t=>pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt (hq t).2 hnb))))
  let E:=fun t=>Real.exp (-(∫ z in 0..t,f z))
  have hE0 : E 0=1 := by simp [E]
  have hEpos : ∀ t,0<E t := fun _=>Real.exp_pos _
  have hEd : ∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t := by
    intro t ht
    have hh := intervalIntegral.integral_hasDerivAt_right (hcf.intervalIntegrable 0 t)
      hcf.stronglyMeasurable.stronglyMeasurableAtFilter hcf.continuousAt
    have hd := hh.neg.exp
    convert hd using 1
    unfold E f q
    rw [max_eq_left ht]
    simp only [Pi.neg_apply]
    ring
  have hlim := shooting_factor_decay E m 0 b k hb hk (fun t ht=>⟨hEpos t,le_trans ha.le (hm t ht).1,lt_of_le_of_lt (hm t ht).2 hnb⟩) hEd
  exact ⟨E,hE0,hEpos,hEd,hlim⟩

end
end ViramelisIV
#print axioms ViramelisIV.shooting_integrating_factor_exists
