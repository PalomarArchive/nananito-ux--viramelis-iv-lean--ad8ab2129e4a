module
public import UnitMomentUniqueness

@[expose] public section


open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ViramelisIV
noncomputable section

def unitClamp (v : ℝ) : UnitInterval := ⟨max 0 (min 1 v),⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩

theorem unitClamp_val (v : ℝ) (hv : 0≤v ∧ v≤1) : (unitClamp v).val=v := by
  simp [unitClamp,min_eq_right hv.2,max_eq_right hv.1]

theorem unitClamp_measurable : Measurable unitClamp := by
  apply Measurable.subtype_mk
  change Measurable (fun v : ℝ => max 0 (min 1 v))
  fun_prop

def restrictedUnitLaw {I : Type*} [MeasurableSpace I] (μ : Measure I) (U V : I→ℝ) (z : ℝ) :
    Measure UnitInterval := Measure.map (fun i=>unitClamp (V i)) (μ.restrict {i | U i<z})

theorem restricted_law_moment {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (U V : I→ℝ) (hU : Measurable U) (hVm : Measurable V) (hV : ∀ i, 0≤V i ∧ V i≤U i)
    (z : ℝ) (hz : z≤1) (k : ℕ) :
    (∫ x : UnitInterval,x.val^k ∂restrictedUnitLaw μ U V z)=
      (∫ i, (if U i<z then (V i)^k else 0) ∂μ) := by
  unfold restrictedUnitLaw
  have hmap : Measurable (fun i=>unitClamp (V i)) := unitClamp_measurable.comp hVm
  rw [integral_map hmap.aemeasurable (by fun_prop)]
  rw [← integral_indicator (measurableSet_lt hU measurable_const)]
  apply integral_congr_ae
  apply ae_of_all
  intro i
  by_cases h : U i<z
  · have hi : i∈{i | U i<z} := h
    rw [indicator_of_mem hi]
    change (unitClamp (V i)).val^k=(if U i<z then (V i)^k else 0)
    rw [ite_eq_left h]
    rw [unitClamp_val _ ⟨(hV i).1,le_trans (hV i).2 (le_trans h.le hz)⟩]
  · have hi : i∉{i | U i<z} := h
    rw [indicator_of_notMem hi]
    change (0:ℝ) = if U i<z then (V i)^k else 0
    rw [ite_eq_right h]

theorem observable_restricted_law_eq
    {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (U V : I→ℝ) (U' V' : J→ℝ)
    (hU : Measurable U) (hVm : Measurable V) (hU' : Measurable U') (hVm' : Measurable V')
    (hV : ∀ i, 0≤V i ∧ V i≤U i) (hV' : ∀ i, 0≤V' i ∧ V' i≤U' i)
    (z : ℝ) (hz : 0≤z ∧ z≤1) (lam : ℕ→ℝ)
    (hl : ∀ n, 0<lam n) (hmono : Antitone lam) (hlim : Tendsto lam atTop (𝓝 0))
    (hObs : ∀ n t, 0≤t → t≤1 → projectionCurve μ U V (lam n) t=projectionCurve ν U' V' (lam n) t) :
    restrictedUnitLaw μ U V z=restrictedUnitLaw ν U' V' z := by
  have : IsFiniteMeasure (restrictedUnitLaw μ U V z) := by unfold restrictedUnitLaw; infer_instance
  have : IsFiniteMeasure (restrictedUnitLaw ν U' V' z) := by unfold restrictedUnitLaw; infer_instance
  apply unit_moments_determine_measure
  intro k
  rw [restricted_law_moment μ U V hU hVm hV z hz.2 k,restricted_law_moment ν U' V' hU' hVm' hV' z hz.2 k]
  exact observable_all_moments μ ν U V U' V' hU hVm hU' hVm' hV hV' k z hz lam hl hmono hlim hObs

theorem restricted_law_rectangle {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (U V : I→ℝ) (_hU : Measurable U) (hVm : Measurable V) (hV : ∀ i, 0≤V i ∧ V i≤U i)
    (z : ℝ) (hz : z≤1) (B : Set ℝ) (hB : MeasurableSet B) :
    restrictedUnitLaw μ U V z (Subtype.val ⁻¹' B)=μ {i | U i<z ∧ V i∈B} := by
  unfold restrictedUnitLaw
  have hmap : Measurable (fun i=>unitClamp (V i)) := unitClamp_measurable.comp hVm
  rw [Measure.map_apply hmap (measurable_subtype_coe hB)]
  rw [Measure.restrict_apply (hmap (measurable_subtype_coe hB))]
  congr 1
  ext i
  simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq]
  constructor
  · rintro ⟨hi,hz'⟩
    rw [unitClamp_val _ ⟨(hV i).1,le_trans (hV i).2 (le_trans hz'.le hz)⟩] at hi
    exact ⟨hz',hi⟩
  · rintro ⟨hz',hi⟩
    exact ⟨by rwa [unitClamp_val _ ⟨(hV i).1,le_trans (hV i).2 (le_trans hz'.le hz)⟩],hz'⟩

theorem observable_rectangles_eq
    {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (U V : I→ℝ) (U' V' : J→ℝ)
    (hU : Measurable U) (hVm : Measurable V) (hU' : Measurable U') (hVm' : Measurable V')
    (hV : ∀ i, 0≤V i ∧ V i≤U i) (hV' : ∀ i, 0≤V' i ∧ V' i≤U' i)
    (z : ℝ) (hz : 0≤z ∧ z≤1) (lam : ℕ→ℝ)
    (hl : ∀ n, 0<lam n) (hmono : Antitone lam) (hlim : Tendsto lam atTop (𝓝 0))
    (hObs : ∀ n t, 0≤t → t≤1 → projectionCurve μ U V (lam n) t=projectionCurve ν U' V' (lam n) t)
    (B : Set ℝ) (hB : MeasurableSet B) :
    μ {i | U i<z ∧ V i∈B}=ν {i | U' i<z ∧ V' i∈B} := by
  rw [← restricted_law_rectangle μ U V hU hVm hV z hz.2 B hB,
      ← restricted_law_rectangle ν U' V' hU' hVm' hV' z hz.2 B hB]
  rw [observable_restricted_law_eq μ ν U V U' V' hU hVm hU' hVm' hV hV' z hz lam hl hmono hlim hObs]

end
end ViramelisIV
#print axioms ViramelisIV.unitClamp_val
#print axioms ViramelisIV.unitClamp_measurable
#print axioms ViramelisIV.restricted_law_moment
#print axioms ViramelisIV.observable_restricted_law_eq
#print axioms ViramelisIV.restricted_law_rectangle
#print axioms ViramelisIV.observable_rectangles_eq
