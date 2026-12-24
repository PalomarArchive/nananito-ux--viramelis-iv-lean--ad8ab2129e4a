module
public import CurveMoments

@[expose] public section


open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ViramelisIV
noncomputable section

theorem bounded_measurable_integrable {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsFiniteMeasure μ]
    (f : I→ℝ) (C : ℝ) (hf : Measurable f) (hb : ∀ i, |f i|≤C) : Integrable f μ := by
  apply Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
  exact ae_of_all _ (fun i => by simpa [Real.norm_eq_abs] using hb i)

theorem truncated_moment_integrable {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsFiniteMeasure μ]
    (U V : I→ℝ) (hU : Measurable U) (hVm : Measurable V) (k : ℕ) (z lam : ℝ)
    (hz : z≤1) (hl : 0≤lam) (hV : ∀ i, 0≤V i ∧ V i≤U i) :
    Integrable (fun i=>truncatedMoment k z (U i) (V i) lam) μ := by
  apply bounded_measurable_integrable μ _ 1
  · unfold truncatedMoment
    fun_prop
  · intro i
    have hh := truncated_moment_cap k z (U i) (V i) lam hz (hV i) hl
    rw [abs_of_nonneg hh.1]
    exact hh.2

theorem raw_moment_integrable {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsFiniteMeasure μ]
    (U V : I→ℝ) (hU : Measurable U) (hVm : Measurable V) (k : ℕ) (z lam : ℝ)
    (hz : z≤1) (hl : 0≤lam) (hV : ∀ i, 0≤V i ∧ V i≤U i) :
    Integrable (fun i=>rawMoment k z (U i) (V i) lam) μ := by
  apply bounded_measurable_integrable μ _ ((1+lam)^k)
  · unfold rawMoment
    exact Measurable.ite (measurableSet_lt hU measurable_const) (by fun_prop) measurable_const
  · intro i
    unfold rawMoment
    by_cases h : U i<z
    · rw [ite_eq_left h,abs_pow]
      have hh := hV i
      have hU1 : U i≤1 := by linarith
      have hV1 : V i≤1 := le_trans hh.2 hU1
      have hprod0 := mul_nonneg hl hh.1
      have hprod1 : lam*V i≤lam := by nlinarith [mul_nonneg hl (show 0≤1-V i by linarith)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [hh.1,hh.2]
    · rw [ite_eq_right h,abs_zero]
      positivity

theorem edge_indicator_integrable {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsFiniteMeasure μ]
    (U : I→ℝ) (hU : Measurable U) (z lam : ℝ) :
    Integrable (fun i=>edgeIndicator z (U i) lam) μ := by
  apply bounded_measurable_integrable μ _ 1
  · unfold edgeIndicator
    exact Measurable.ite (edgeSet_measurable z U hU lam) measurable_const measurable_const
  · intro i
    unfold edgeIndicator
    split <;> norm_num

theorem coefficient_integrable {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsFiniteMeasure μ]
    (U V : I→ℝ) (hU : Measurable U) (hVm : Measurable V) (k j : ℕ) (z : ℝ)
    (hz : z≤1) (hV : ∀ i, 0≤V i ∧ V i≤U i) :
    Integrable (fun i=>truncatedCoefficient k j z (U i) (V i)) μ := by
  apply bounded_measurable_integrable μ _ (k.choose j)
  · unfold truncatedCoefficient
    exact Measurable.ite (measurableSet_lt hU measurable_const) (by fun_prop) measurable_const
  · intro i
    have hh := truncated_coefficient_bound k j z (U i) (V i) hz (hV i)
    rw [abs_of_nonneg hh.1]
    exact hh.2

theorem observable_curve_moment_identification
    {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (U V : I→ℝ) (U' V' : J→ℝ)
    (hU : Measurable U) (hVm : Measurable V) (hU' : Measurable U') (hVm' : Measurable V')
    (hV : ∀ i, 0≤V i ∧ V i≤U i) (hV' : ∀ i, 0≤V' i ∧ V' i≤U' i)
    (k : ℕ) (hk : k≠0) (z : ℝ) (hz : 0≤z ∧ z≤1) (lam : ℕ→ℝ)
    (hl : ∀ n, 0<lam n) (hmono : Antitone lam) (hlim : Tendsto lam atTop (𝓝 0))
    (hObs : ∀ n t, 0≤t → t≤1 → projectionCurve μ U V (lam n) t=projectionCurve ν U' V' (lam n) t) :
    (∫ i, (if U i<z then (V i)^k else 0) ∂μ)=
      (∫ i, (if U' i<z then (V' i)^k else 0) ∂ν) := by
  have hM := fun n => truncated_moment_integrable μ U V hU hVm k z (lam n) hz.2 (hl n).le hV
  have hM' := fun n => truncated_moment_integrable ν U' V' hU' hVm' k z (lam n) hz.2 (hl n).le hV'
  apply two_measure_moment_identification μ ν U V U' V' hU hU' k hk z hz.2 lam hl hmono hlim hV hV'
       hM hM'
       (fun n => raw_moment_integrable μ U V hU hVm k z (lam n) hz.2 (hl n).le hV)
       (fun n => raw_moment_integrable ν U' V' hU' hVm' k z (lam n) hz.2 (hl n).le hV')
       (fun n => edge_indicator_integrable μ U hU z (lam n))
       (fun n => edge_indicator_integrable ν U' hU' z (lam n))
       (fun j _ => coefficient_integrable μ U V hU hVm k j z hz.2 hV)
       (fun j _ => coefficient_integrable ν U' V' hU' hVm' k j z hz.2 hV')
  intro n
  exact curves_determine_truncated_moments μ ν U V U' V' k hk z (lam n) hz (hl n).le hV hV' (hM n) (hM' n) (hObs n)

end
end ViramelisIV
#print axioms ViramelisIV.bounded_measurable_integrable
#print axioms ViramelisIV.truncated_moment_integrable
#print axioms ViramelisIV.raw_moment_integrable
#print axioms ViramelisIV.edge_indicator_integrable
#print axioms ViramelisIV.coefficient_integrable
#print axioms ViramelisIV.observable_curve_moment_identification
