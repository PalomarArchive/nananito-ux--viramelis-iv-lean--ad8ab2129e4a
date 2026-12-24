module
public import DynamicsPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


open Set MeasureTheory
namespace ViramelisIV
noncomputable section

theorem strip_potential_integral (b H c η m r : ℝ)
    (hb : 0<b ∧ b<1) (hη : η≠0)
    (hstate : ∀ z ∈ uIcc r m, (0<z ∧ z<1) ∧ z≠b) :
    stripPotential b r η m-stripPotential b r η r =
      -(∫ z in r..m, (activeF b H c z-activeF b H c r)/(η*M z*(z-b))) := by
  let f := fun z : ℝ => -(activeF b H c z-activeF b H c r)/(η*M z*(z-b))
  have hd : ∀ z ∈ uIcc r m, HasDerivAt (stripPotential b r η) (f z) z :=
    fun z hz => strip_potential_deriv b H c η z r hb hη (hstate z hz).1 (hstate z hz).2
  have hn : ContinuousOn (fun z : ℝ => -(activeF b H c z-activeF b H c r)) (uIcc r m) := by
    unfold activeF
    fun_prop
  have hden : ContinuousOn (fun z : ℝ => η*M z*(z-b)) (uIcc r m) := by
    unfold M
    fun_prop
  have hc : ContinuousOn f (uIcc r m) := hn.div hden (fun z hz => by
    have hh := hstate z hz
    change η*M z*(z-b)≠0
    unfold M
    exact mul_ne_zero (mul_ne_zero hη (mul_ne_zero hh.1.1.ne' (sub_ne_zero.mpr hh.1.2.ne'))) (sub_ne_zero.mpr hh.2))
  have hi : IntervalIntegrable f volume r m := hc.intervalIntegrable
  have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi).symm
  rw [h]
  unfold f
  simp_rw [neg_div]
  rw [intervalIntegral.integral_neg]

theorem attracting_energy_derivative_nonpositive (b H c k m r : ℝ)
    (hstrip : (b<m ∧ b<r ∧ 0<1/2-k*b) ∨ (m<b ∧ r<b ∧ 1/2-k*b<0)) :
    (nullcline b k m-nullcline b k r)*(activeF b H c m-activeF b H c r) ≤ 0 := by
  by_cases he : m=r
  · subst m
    simp
  · rcases hstrip with h|h
    · exact (upper_strip_energy_negative b H c k m r h.1 h.2.1 he h.2.2).le
    · exact (lower_strip_energy_negative b H c k m r h.1 h.2.1 he h.2.2).le

theorem attracting_energy_nonincreasing (x m : ℝ → ℝ) (s t b H c k η r : ℝ)
    (hst : s<t) (hb : 0<b ∧ b<1) (hη : 0<η) (hf : activeF b H c r=0)
    (hc : ContinuousOn (fun z => activeEnergy b r (nullcline b k r) η (x z) (m z)) (Icc s t))
    (hstate : ∀ z ∈ Ioo s t, (0<x z ∧ x z<1) ∧ (0<m z ∧ m z<1))
    (hstrip : ∀ z ∈ Ioo s t, (b<m z ∧ b<r ∧ 0<1/2-k*b) ∨ (m z<b ∧ r<b ∧ 1/2-k*b<0))
    (hxd : ∀ z ∈ Ioo s t, HasDerivAt x (X (x z)*activeF b H c (m z)) z)
    (hmd : ∀ z ∈ Ioo s t, HasDerivAt m (η*M (m z)*activeB b k (x z) (m z)) z) :
    activeEnergy b r (nullcline b k r) η (x t) (m t) ≤
      activeEnergy b r (nullcline b k r) η (x s) (m s) := by
  let v := fun z : ℝ => (nullcline b k (m z)-nullcline b k r)*(activeF b H c (m z)-activeF b H c r)
  apply derivative_nonpositive_endpoint _ v s t hst hc
  · intro z hz
    have hh := hstate z hz
    have hne : m z≠b := by rcases hstrip z hz with h|h <;> linarith [h.1]
    have h := active_energy_derivative x m z b H c k η (nullcline b k r) r hb hη hh.1 hh.2 hne (hxd z hz) (hmd z hz)
    rw [hf,mul_zero,zero_add] at h
    simpa [v,hf] using h
  · intro z hz
    exact attracting_energy_derivative_nonpositive b H c k (m z) r (hstrip z hz)

theorem attracting_energy_strict (x m : ℝ → ℝ) (s t b H c k η r : ℝ)
    (hst : s<t) (hb : 0<b ∧ b<1) (hη : 0<η) (hf : activeF b H c r=0)
    (hc : ContinuousOn (fun z => activeEnergy b r (nullcline b k r) η (x z) (m z)) (Icc s t))
    (hstate : ∀ z ∈ Ioo s t, (0<x z ∧ x z<1) ∧ (0<m z ∧ m z<1) ∧ m z≠r)
    (hstrip : ∀ z ∈ Ioo s t, (b<m z ∧ b<r ∧ 0<1/2-k*b) ∨ (m z<b ∧ r<b ∧ 1/2-k*b<0))
    (hxd : ∀ z ∈ Ioo s t, HasDerivAt x (X (x z)*activeF b H c (m z)) z)
    (hmd : ∀ z ∈ Ioo s t, HasDerivAt m (η*M (m z)*activeB b k (x z) (m z)) z) :
    activeEnergy b r (nullcline b k r) η (x t) (m t) <
      activeEnergy b r (nullcline b k r) η (x s) (m s) := by
  let v := fun z : ℝ => (nullcline b k (m z)-nullcline b k r)*(activeF b H c (m z)-activeF b H c r)
  apply derivative_negative_endpoint _ v s t hst hc
  · intro z hz
    have hh := hstate z hz
    have hne : m z≠b := by rcases hstrip z hz with h|h <;> linarith [h.1]
    have h := active_energy_derivative x m z b H c k η (nullcline b k r) r hb hη hh.1 hh.2.1 hne (hxd z hz) (hmd z hz)
    rw [hf,mul_zero,zero_add] at h
    simpa [v,hf] using h
  · intro z hz
    have hne := (hstate z hz).2.2
    rcases hstrip z hz with h|h
    · exact upper_strip_energy_negative b H c k (m z) r h.1 h.2.1 hne h.2.2
    · exact lower_strip_energy_negative b H c k (m z) r h.1 h.2.1 hne h.2.2

theorem upward_logit_growth (x : ℝ → ℝ) (v : ℝ → ℝ) (s t δ : ℝ)
    (hst : s<t) (hcont : ContinuousOn (fun z => logit (x z)-δ*z) (Icc s t))
    (hstate : ∀ z ∈ Ioo s t, 0<x z ∧ x z<1)
    (hxd : ∀ z ∈ Ioo s t, HasDerivAt x (X (x z)*v z) z)
    (hv : ∀ z ∈ Ioo s t, δ≤v z) :
    logit (x s)+δ*(t-s) ≤ logit (x t) := by
  have h := derivative_nonpositive_endpoint (fun z => -(logit (x z)-δ*z)) (fun z=> -(v z-δ)) s t hst
     hcont.neg (by
       intro z hz
       have h1 := (logit_derivative_along x z _ (hstate z hz) (hxd z hz)).sub ((hasDerivAt_id z).const_mul δ)
       convert h1.neg using 1
       · rfl
       · ring) (fun z hz => by linarith [hv z hz])
  linarith

theorem adversarial_route_logit_bound (x y : ℝ → ℝ) (s t γ cx h : ℝ)
    (hst : s<t) (hg : 0<γ)
    (hcont : ContinuousOn (fun z => logit (x z)-(h-cx)*z) (Icc s t))
    (hstate : ∀ z ∈ Ioo s t, (0<x z ∧ x z<1) ∧ 0≤y z)
    (hxd : ∀ z ∈ Ioo s t, HasDerivAt x (X (x z)*(γ*y z+h-cx)) z) :
    logit (x s)+(h-cx)*(t-s) ≤ logit (x t) := by
  apply upward_logit_growth x (fun z => γ*y z+h-cx) s t (h-cx) hst hcont
  · exact fun z hz => (hstate z hz).1
  · exact hxd
  · intro z hz
    have hh := mul_nonneg hg.le (hstate z hz).2
    linarith

end
end ViramelisIV
#print axioms ViramelisIV.strip_potential_integral
#print axioms ViramelisIV.attracting_energy_derivative_nonpositive
#print axioms ViramelisIV.attracting_energy_nonincreasing
#print axioms ViramelisIV.attracting_energy_strict
#print axioms ViramelisIV.upward_logit_growth
#print axioms ViramelisIV.adversarial_route_logit_bound
