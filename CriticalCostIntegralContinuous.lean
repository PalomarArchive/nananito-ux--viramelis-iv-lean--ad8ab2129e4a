module
public import CriticalCostPathUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem exponential_improper_tail_bound (f : ℝ→ℝ) (C δ I T : ℝ)
    (hC : 0≤C) (hδ : 0<δ) (hT : 0≤T)
    (hint : ∀ t≥0,IntervalIntegrable f volume 0 t)
    (hf : ∀ t≥0,|f t|≤C*Real.exp (-δ*t))
    (hI : Tendsto (fun t=>∫ u in 0..t,f u) atTop (𝓝 I)) :
    |I-(∫ u in 0..T,f u)|≤C/δ*Real.exp (-δ*T) := by
  let Q:=fun t=>C/δ*(1-Real.exp (-δ*t))
  have hQ : ∀ t,HasDerivAt Q (C*Real.exp (-δ*t)) t := by
    intro t
    have hh := ((((hasDerivAt_id t).const_mul (-δ)).exp).const_sub 1).const_mul (C/δ)
    convert hh using 1
    · unfold Q; rfl
    · simp only [id_eq]
      field_simp [hδ.ne']
  have hQc : Continuous (fun t=>C*Real.exp (-δ*t)) := by fun_prop
  have htend : Tendsto (fun t=>|(∫ u in 0..t,f u)-(∫ u in 0..T,f u)|) atTop
      (𝓝 |I-(∫ u in 0..T,f u)|) := (hI.sub_const _).abs
  apply le_of_tendsto htend
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht0 : 0≤t := le_trans hT ht
  have hInt : IntervalIntegrable f volume T t := (hint t ht0).mono_set (by
    rw [uIcc_of_le ht,uIcc_of_le ht0]; exact Icc_subset_Icc_left hT)
  have heq : (∫ u in 0..t,f u)-(∫ u in 0..T,f u)=∫ u in T..t,f u := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint T hT) hInt]
  rw [heq]
  have hcmp := intervalIntegral.integral_mono_on ht hInt.abs (hQc.intervalIntegrable T t) (fun u hu=>hf u (le_trans hT hu.1))
  have habs : |∫ u in T..t,f u|≤∫ u in T..t,|f u| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f:=f) (μ:=volume) ht
  have hQi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz=>hQ z) (hQc.intervalIntegrable T t)
  rw [hQi] at hcmp
  have hQle : Q t-Q T≤C/δ*Real.exp (-δ*T) := by
    unfold Q
    nlinarith [mul_nonneg (div_nonneg hC hδ.le) (Real.exp_pos (-δ*t)).le]
  exact le_trans habs (le_trans hcmp hQle)

theorem exponential_improper_continuous_from_finite (f : ℝ→ℝ→ℝ) (I : ℝ→ℝ) (c C δ : ℝ)
    (hC : 0≤C) (hδ : 0<δ)
    (hbase : (∀ t≥0,IntervalIntegrable (f c) volume 0 t) ∧ (∀ t≥0,|f c t|≤C*Real.exp (-δ*t)) ∧
      Tendsto (fun t=>∫ u in 0..t,f c u) atTop (𝓝 (I c)))
    (hnear : ∀ᶠ z in 𝓝 c,(∀ t≥0,IntervalIntegrable (f z) volume 0 t) ∧
      (∀ t≥0,|f z t|≤C*Real.exp (-δ*t)) ∧ Tendsto (fun t=>∫ u in 0..t,f z u) atTop (𝓝 (I z)))
    (hfinite : ∀ T≥0,ContinuousAt (fun z=>∫ u in 0..T,f z u) c) :
    ContinuousAt I c := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim : Tendsto (fun t : ℝ=>C/δ*Real.exp (-δ*t)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
    simpa using hh.const_mul (C/δ)
  obtain ⟨T,hT⟩ := (eventually_atTop.mp (hlim (Iio_mem_nhds (show (0:ℝ)<ε/3 by positivity))))
  let S:=max T 0
  have hS : 0≤S := le_max_right _ _
  have hs : C/δ*Real.exp (-δ*S)<ε/3 := hT S (le_max_left _ _)
  have hb := exponential_improper_tail_bound (f c) C δ (I c) S hC hδ hS hbase.1 hbase.2.1 hbase.2.2
  have hfin : ∀ᶠ z in 𝓝 c,|(∫ u in 0..S,f z u)-(∫ u in 0..S,f c u)|<ε/3 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hfinite S hS).tendsto (ε/3) (by positivity)
  filter_upwards [hnear,hfin] with z hz hfinz
  have hzB := exponential_improper_tail_bound (f z) C δ (I z) S hC hδ hS hz.1 hz.2.1 hz.2.2
  rw [Real.dist_eq]
  have he : I z-I c=(I z-(∫ u in 0..S,f z u))+((∫ u in 0..S,f z u)-(∫ u in 0..S,f c u))+((∫ u in 0..S,f c u)-I c) := by ring
  rw [he]
  have h1 := abs_add_le (I z-(∫ u in 0..S,f z u)+((∫ u in 0..S,f z u)-(∫ u in 0..S,f c u))) ((∫ u in 0..S,f c u)-I c)
  have h2 := abs_add_le (I z-(∫ u in 0..S,f z u)) ((∫ u in 0..S,f z u)-(∫ u in 0..S,f c u))
  rw [abs_sub_comm (∫ u in 0..S,f c u) (I c)] at h1
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.exponential_improper_tail_bound
#print axioms ViramelisIV.exponential_improper_continuous_from_finite