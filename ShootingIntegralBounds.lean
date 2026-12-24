module
public import ShootingFactorExists

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_factor_exponential_bound (E m : ℝ→ℝ) (b k : ℝ)
    (hb : 0<b) (hk : k<shootingK0 b)
    (hstate : ∀ t≥0,0<E t ∧ 0≤m t ∧ m t<b)
    (hE0 : E 0=1)
    (hEd : ∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t) :
    ∀ t≥0,E t≤Real.exp (-(shootingK0 b-k)/b*t) := by
  let δ:=(shootingK0 b-k)/b
  have hδ : 0<δ := div_pos (sub_pos.mpr hk) hb
  have hweighted : ∀ t≥0,HasDerivAt (fun u=>Real.exp (δ*u)*E u)
      (Real.exp (δ*t)*E t*(δ-shootingSlope b k (m t))) t := by
    intro t ht
    convert (((hasDerivAt_id t).const_mul δ).exp.mul (hEd t ht)) using 1
    · funext u; simp
    · simp only [id_eq]; ring
  intro t ht
  have hh := path_antitone _ _ 0 hweighted (by
    intro u hu
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le (hstate u hu).1.le)
      (sub_nonpos.mpr (shooting_slope_lower_bound b k (m u) hb hk (hstate u hu).2))) 0 t le_rfl ht
  rw [hE0,mul_zero,Real.exp_zero,one_mul] at hh
  have h' : E t≤1/Real.exp (δ*t) := (le_div_iff₀ (Real.exp_pos _)).mpr (by nlinarith)
  rw [one_div,←Real.exp_neg] at h'
  convert h' using 1
  unfold δ
  rw [neg_div,neg_mul]

theorem exponential_dominated_improper_integral (f : ℝ→ℝ) (C δ : ℝ)
    (hC : 0≤C) (hδ : 0<δ)
    (hint : ∀ t≥0,IntervalIntegrable f volume 0 t)
    (hf : ∀ t≥0,0≤f t ∧ f t≤C*Real.exp (-δ*t)) :
    ∃ I,0≤I ∧ I≤C/δ ∧ Tendsto (fun t=>∫ u in 0..t,f u) atTop (𝓝 I) := by
  let P:=fun t=>∫ z in 0..t,f z
  let Q:=fun t=>C/δ*(1-Real.exp (-δ*t))
  have hQ : ∀ t,HasDerivAt Q (C*Real.exp (-δ*t)) t := by
    intro t
    have hh := ((((hasDerivAt_id t).const_mul (-δ)).exp).const_sub 1).const_mul (C/δ)
    convert hh using 1
    · unfold Q; rfl
    · simp only [id_eq]
      field_simp [hδ.ne']
  have hQc : Continuous (fun t=>C*Real.exp (-δ*t)) := by fun_prop
  have hQint : ∀ t≥0,(∫ z in 0..t,C*Real.exp (-δ*z))=Q t := by
    intro t _
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz=>hQ z) (hQc.intervalIntegrable 0 t)
    simpa [Q] using hh
  have hmono : MonotoneOn P (Ici 0) := by
    intro s hs t ht hst
    have hInt : IntervalIntegrable f volume s t := (hint t ht).mono_set (by rw [uIcc_of_le hst,uIcc_of_le ht]; exact Icc_subset_Icc_left hs)
    have hnon := intervalIntegral.integral_nonneg (μ:=volume) hst (fun z hz=>(hf z (le_trans hs hz.1)).1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint s hs) hInt
    unfold P
    linarith
  have hb : ∀ t≥0,0≤P t ∧ P t≤C/δ := by
    intro t ht
    have hp := intervalIntegral.integral_nonneg (μ:=volume) ht (fun z hz=>(hf z hz.1).1)
    have hcmp := intervalIntegral.integral_mono_on ht (hint t ht) (hQc.intervalIntegrable 0 t) (fun z hz=>(hf z hz.1).2)
    rw [hQint t ht] at hcmp
    have hQle : Q t≤C/δ := by unfold Q; nlinarith [mul_nonneg (div_nonneg hC hδ.le) (Real.exp_pos (-δ*t)).le]
    exact ⟨hp,le_trans hcmp hQle⟩
  exact monotone_tail_limit P 0 0 (C/δ) hmono hb

end
end ViramelisIV
#print axioms ViramelisIV.shooting_factor_exponential_bound
#print axioms ViramelisIV.exponential_dominated_improper_integral
