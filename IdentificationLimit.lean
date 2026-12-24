module
public import CoefficientIdentification
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section


open Set MeasureTheory Filter
open scoped Topology ENNReal BigOperators
namespace ViramelisIV
noncomputable section

def edgeSet {I : Type*} (z : ℝ) (U : I → ℝ) (lam : ℝ) : Set I :=
  {i | z-lam≤U i ∧ U i<z}

theorem edgeSet_measurable {I : Type*} [MeasurableSpace I] (z : ℝ) (U : I → ℝ)
    (hU : Measurable U) (lam : ℝ) : MeasurableSet (edgeSet z U lam) :=
  (measurableSet_le measurable_const hU).inter (measurableSet_lt hU measurable_const)

theorem edgeSet_integral {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (z : ℝ) (U : I → ℝ) (hU : Measurable U) (lam : ℝ) :
    (∫ i, edgeIndicator z (U i) lam ∂μ)=(μ (edgeSet z U lam)).toReal := by
  have he : (fun i => edgeIndicator z (U i) lam) = (edgeSet z U lam).indicator (fun _ => (1:ℝ)) := by
    funext i
    by_cases h : i ∈ edgeSet z U lam
    · have hh : z-lam≤U i ∧ U i<z := h
      unfold edgeIndicator
      rw [ite_eq_left hh,Set.indicator_of_mem h]
    · have hh : ¬ (z-lam≤U i ∧ U i<z) := h
      unfold edgeIndicator
      rw [ite_eq_right hh,Set.indicator_of_notMem h]
  rw [he,integral_indicator (edgeSet_measurable z U hU lam),setIntegral_const]
  simp [measureReal_def]

theorem edgeSet_antitone {I : Type*} (z : ℝ) (U : I → ℝ) (lam : ℕ → ℝ)
    (hmono : Antitone lam) : Antitone (fun n => edgeSet z U (lam n)) := by
  intro i j hij x hx
  exact ⟨by linarith [hx.1,hmono hij],hx.2⟩

theorem edgeSet_empty_intersection {I : Type*} (z : ℝ) (U : I → ℝ) (lam : ℕ → ℝ)
    (hlim : Tendsto lam atTop (𝓝 0)) :
    (⋂ n, edgeSet z U (lam n))=∅ := by
  ext i
  simp only [mem_iInter,mem_empty_iff_false,iff_false]
  intro hi
  have hz : U i<z := (hi 0).2
  obtain ⟨j,hj⟩ := (hlim.eventually (gt_mem_nhds (show 0<z-U i by linarith))).exists
  have hj' : lam j<z-U i := hj
  have h := (hi j).1
  linarith

theorem edge_integral_tendsto_zero {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsFiniteMeasure μ]
    (z : ℝ) (U : I → ℝ) (hU : Measurable U) (lam : ℕ → ℝ)
    (hmono : Antitone lam) (hlim : Tendsto lam atTop (𝓝 0)) :
    Tendsto (fun n=>∫ i, edgeIndicator z (U i) (lam n) ∂μ) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop
    (μ:=μ) (s:=fun n=>edgeSet z U (lam n))
    (fun n => (edgeSet_measurable z U hU (lam n)).nullMeasurableSet)
    (edgeSet_antitone z U lam hmono) ⟨0,measure_ne_top μ _⟩
  rw [edgeSet_empty_intersection z U lam hlim,measure_empty] at h
  have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  change Tendsto (fun n => (μ (edgeSet z U (lam n))).toReal) atTop (𝓝 ((0:ℝ≥0∞).toReal)) at ht
  rw [ENNReal.toReal_zero] at ht
  simpa only [edgeSet_integral μ z U hU] using ht

theorem two_measure_moment_identification
    {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (U V : I → ℝ) (U' V' : J → ℝ) (hU : Measurable U) (hU' : Measurable U')
    (k : ℕ) (hk : k≠0) (z : ℝ) (hz : z≤1) (lam : ℕ → ℝ)
    (hl : ∀ i, 0<lam i) (hmono : Antitone lam) (hlim : Tendsto lam atTop (𝓝 0))
    (hV : ∀ i, 0≤V i ∧ V i≤U i) (hV' : ∀ i, 0≤V' i ∧ V' i≤U' i)
    (hM : ∀ n, Integrable (fun i=>truncatedMoment k z (U i) (V i) (lam n)) μ)
    (hM' : ∀ n, Integrable (fun i=>truncatedMoment k z (U' i) (V' i) (lam n)) ν)
    (hR : ∀ n, Integrable (fun i=>rawMoment k z (U i) (V i) (lam n)) μ)
    (hR' : ∀ n, Integrable (fun i=>rawMoment k z (U' i) (V' i) (lam n)) ν)
    (hE : ∀ n, Integrable (fun i=>edgeIndicator z (U i) (lam n)) μ)
    (hE' : ∀ n, Integrable (fun i=>edgeIndicator z (U' i) (lam n)) ν)
    (hC : ∀ j ∈ Finset.range (k+1), Integrable (fun i=>truncatedCoefficient k j z (U i) (V i)) μ)
    (hC' : ∀ j ∈ Finset.range (k+1), Integrable (fun i=>truncatedCoefficient k j z (U' i) (V' i)) ν)
    (hObs : ∀ n, (∫ i,truncatedMoment k z (U i) (V i) (lam n) ∂μ)=
      (∫ i,truncatedMoment k z (U' i) (V' i) (lam n) ∂ν)) :
    (∫ i, (if U i<z then (V i)^k else 0) ∂μ)=
      (∫ i, (if U' i<z then (V' i)^k else 0) ∂ν) := by
  let a := fun j : ℕ => (-1:ℝ)^j*(∫ i,truncatedCoefficient k j z (U i) (V i) ∂μ)
  let b := fun j : ℕ => (-1:ℝ)^j*(∫ i,truncatedCoefficient k j z (U' i) (V' i) ∂ν)
  let err := fun n => (∫ i,edgeIndicator z (U i) (lam n) ∂μ)+(∫ i,edgeIndicator z (U' i) (lam n) ∂ν)
  have he : Tendsto err atTop (𝓝 0) := by
    have hh := (edge_integral_tendsto_zero μ z U hU lam hmono hlim).add
      (edge_integral_tendsto_zero ν z U' hU' lam hmono hlim)
    simpa [err] using hh
  have hb : ∀ n, |(∑ j ∈ Finset.range (k+1), a j*(lam n)^j)-
      (∑ j ∈ Finset.range (k+1), b j*(lam n)^j)|≤(lam n)^k*err n := by
    intro n
    have h1 := measure_expansion_error μ U V k hk z (lam n) hz (hl n).le hV (hM n) (hR n) (hE n) hC
    have h2 := measure_expansion_error ν U' V' k hk z (lam n) hz (hl n).le hV' (hM' n) (hR' n) (hE' n) hC'
    let P := ∑ j ∈ Finset.range (k+1), (-lam n)^j*(∫ i,truncatedCoefficient k j z (U i) (V i) ∂μ)
    let Q := ∑ j ∈ Finset.range (k+1), (-lam n)^j*(∫ i,truncatedCoefficient k j z (U' i) (V' i) ∂ν)
    let O := ∫ i,truncatedMoment k z (U i) (V i) (lam n) ∂μ
    have ha : (∑ j ∈ Finset.range (k+1), a j*(lam n)^j)=P := by
      unfold a P
      apply Finset.sum_congr rfl
      intro j hj
      rw [show -lam n=(-1:ℝ)*lam n by ring,mul_pow]
      ring
    have hb' : (∑ j ∈ Finset.range (k+1), b j*(lam n)^j)=Q := by
      unfold b Q
      apply Finset.sum_congr rfl
      intro j hj
      rw [show -lam n=(-1:ℝ)*lam n by ring,mul_pow]
      ring
    rw [ha,hb']
    rw [← hObs n] at h2
    have hh : |P-Q| ≤ |O-P|+|O-Q| := by
      rw [show P-Q= -(O-P)+(O-Q) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    change |O-P|≤_ at h1
    change |O-Q|≤_ at h2
    unfold err
    nlinarith
  have hk' := coefficient_identification a b k lam err hl hlim he hb k le_rfl
  unfold a b at hk'
  have hn : (-1:ℝ)^k≠0 := pow_ne_zero _ (by norm_num)
  have h := mul_left_cancel₀ hn hk'
  simpa only [last_moment_coefficient] using h

end
end ViramelisIV
#print axioms ViramelisIV.edgeSet_measurable
#print axioms ViramelisIV.edgeSet_integral
#print axioms ViramelisIV.edgeSet_antitone
#print axioms ViramelisIV.edgeSet_empty_intersection
#print axioms ViramelisIV.edge_integral_tendsto_zero
#print axioms ViramelisIV.two_measure_moment_identification
