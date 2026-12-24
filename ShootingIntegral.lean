module
public import UpperRightComplete
public import ShootingSign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_slope_lower_bound (b k m : ℝ)
    (hb : 0<b) (hk : k<1/(2*b)) (hm : 0≤m ∧ m<b) :
    (1/(2*b)-k)/b≤shootingSlope b k m := by
  unfold shootingSlope
  apply (div_le_div_iff₀ hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hm.2.ne'))).mpr
  have hh : (b-m)^2≤b^2 := by nlinarith [mul_nonneg hm.1 (show 0≤2*b-m by linarith [hm.2])]
  nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hh)]

theorem shooting_factor_decay (E m : ℝ→ℝ) (s b k : ℝ)
    (hb : 0<b) (hk : k<1/(2*b))
    (hstate : ∀ t≥s,0<E t ∧ 0≤m t ∧ m t<b)
    (hEd : ∀ t≥s,HasDerivAt E (-E t*shootingSlope b k (m t)) t) :
    Tendsto E atTop (𝓝 0) := by
  let δ:=(1/(2*b)-k)/b
  have hδ : 0<δ := div_pos (sub_pos.mpr hk) hb
  have hweighted : ∀ t≥s, HasDerivAt (fun u=>Real.exp (δ*u)*E u)
      (Real.exp (δ*t)*E t*(δ-shootingSlope b k (m t))) t := by
    intro t ht
    convert (((hasDerivAt_id t).const_mul δ).exp.mul (hEd t ht)) using 1
    · funext u; simp
    · simp only [id_eq]; ring
  have hbound : ∀ t≥s,E t≤(Real.exp (δ*s)*E s)*Real.exp (-δ*t) := by
    intro t ht
    have hh := path_antitone _ _ s hweighted (by
      intro u hu
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le (hstate u hu).1.le)
        (sub_nonpos.mpr (shooting_slope_lower_bound b k (m u) hb hk (hstate u hu).2))) s t le_rfl ht
    have hp := Real.exp_pos (δ*t)
    have h' : E t≤(Real.exp (δ*s)*E s)/Real.exp (δ*t) :=
      (le_div_iff₀ hp).mpr (by nlinarith)
    rw [show -δ*t= -(δ*t) by ring,Real.exp_neg,← div_eq_mul_inv]
    exact h'
  have hl : Tendsto (fun t : ℝ=>-δ*t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)
  have he := (Real.tendsto_exp_atBot.comp hl).const_mul (Real.exp (δ*s)*E s)
  rw [mul_zero] at he
  apply squeeze_zero' _ _ he
  · filter_upwards [eventually_ge_atTop s] with t ht
    exact (hstate t ht).1.le
  · filter_upwards [eventually_ge_atTop s] with t ht
    exact hbound t ht

theorem shooting_variation_integral (x m E : ℝ→ℝ) (s t b k H c η : ℝ)
    (hst : s≤t)
    (hm : ∀ u∈Icc s t,m u≠b)
    (hxd : ∀ u∈Icc s t,HasDerivAt x (X (x u)*shootingG b H c η (m u)) u)
    (hmd : ∀ u∈Icc s t,HasDerivAt m (shootingF b k (m u)-x u) u)
    (hEd : ∀ u∈Icc s t,HasDerivAt E (-E u*shootingSlope b k (m u)) u)
    (hint : IntervalIntegrable (fun u=>E u*X (x u)*shootingG b H c η (m u)) volume s t) :
    (∫ u in s..t,E u*X (x u)*shootingG b H c η (m u)) =
      E s*(shootingF b k (m s)-x s)-E t*(shootingF b k (m t)-x t) := by
  have hder : ∀ u∈uIcc s t, HasDerivAt (fun z=>E z*(shootingF b k (m z)-x z))
      (-(E u*X (x u)*shootingG b H c η (m u))) u := by
    intro u hu
    rw [uIcc_of_le hst] at hu
    convert shooting_variation_w x m E u b k H c η (hm u hu) (hxd u hu) (hmd u hu) (hEd u hu) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint.neg
  rw [intervalIntegral.integral_neg] at h
  linarith

theorem shooting_integral_cancellation (x m E : ℝ→ℝ) (s b k H c η : ℝ)
    (hm : ∀ u≥s,m u≠b)
    (hxd : ∀ u≥s,HasDerivAt x (X (x u)*shootingG b H c η (m u)) u)
    (hmd : ∀ u≥s,HasDerivAt m (shootingF b k (m u)-x u) u)
    (hEd : ∀ u≥s,HasDerivAt E (-E u*shootingSlope b k (m u)) u)
    (hint : ∀ t≥s,IntervalIntegrable (fun u=>E u*X (x u)*shootingG b H c η (m u)) volume s t)
    (hstart : shootingF b k (m s)=x s)
    (hEnd : Tendsto (fun t=>E t*(shootingF b k (m t)-x t)) atTop (𝓝 0)) :
    Tendsto (fun t=>∫ u in s..t,E u*X (x u)*shootingG b H c η (m u)) atTop (𝓝 0) := by
  have hl := hEnd.neg
  rw [neg_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop s] with t ht
  have he := shooting_variation_integral x m E s t b k H c η ht (fun u hu=>hm u hu.1)
    (fun u hu=>hxd u hu.1) (fun u hu=>hmd u hu.1) (fun u hu=>hEd u hu.1) (hint t ht)
  rw [hstart,sub_self,mul_zero,zero_sub] at he
  exact he.symm

end
end ViramelisIV
#print axioms ViramelisIV.shooting_slope_lower_bound
#print axioms ViramelisIV.shooting_factor_decay
#print axioms ViramelisIV.shooting_variation_integral
#print axioms ViramelisIV.shooting_integral_cancellation
