module
public import ObservableIdentification

@[expose] public section


open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ViramelisIV
noncomputable section

def projectionSet {I : Type*} (U V : I→ℝ) (lam z : ℝ) : Set I :=
  {i | U i+lam*V i<z}

theorem projectionSet_monotone {I : Type*} (U V : I→ℝ) (lam : ℕ→ℝ) (z : ℝ)
    (hmono : Antitone lam) (hV : ∀ i, 0≤V i) :
    Monotone (fun n => projectionSet U V (lam n) z) := by
  intro i j hij x hx
  have hh := mul_le_mul_of_nonneg_right (hmono hij) (hV x)
  exact lt_of_le_of_lt (by linarith : U x+lam j*V x≤U x+lam i*V x) hx

theorem projectionSet_union {I : Type*} (U V : I→ℝ) (lam : ℕ→ℝ) (z : ℝ)
    (hl : ∀ n, 0≤lam n) (hlim : Tendsto lam atTop (𝓝 0)) (hV : ∀ i, 0≤V i) :
    (⋃ n, projectionSet U V (lam n) z)={i | U i<z} := by
  ext i
  simp only [mem_iUnion,mem_ofPred_eq]
  constructor
  · rintro ⟨n,hn⟩
    change U i+lam n*V i<z at hn
    have hh := mul_nonneg (hl n) (hV i)
    linarith
  · intro hi
    have hlim' : Tendsto (fun n => lam n*V i) atTop (𝓝 0) := by
      simpa using hlim.mul_const (V i)
    obtain ⟨n,hn⟩ := (hlim'.eventually (gt_mem_nhds (show 0<z-U i by linarith))).exists
    exact ⟨n,by change U i+lam n*V i<z; change lam n*V i<z-U i at hn; linarith⟩

theorem observable_mass_limit {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsFiniteMeasure μ]
    (U V : I→ℝ) (lam : ℕ→ℝ) (z : ℝ)
    (hl : ∀ n, 0≤lam n) (hmono : Antitone lam) (hlim : Tendsto lam atTop (𝓝 0))
    (hV : ∀ i, 0≤V i) :
    Tendsto (fun n=>projectionCurve μ U V (lam n) z) atTop (𝓝 ((μ {i | U i<z}).toReal)) := by
  have h := tendsto_measure_iUnion_atTop (μ:=μ) (s:=fun n=>projectionSet U V (lam n) z)
    (projectionSet_monotone U V lam z hmono hV)
  rw [projectionSet_union U V lam z hl hlim hV] at h
  have ht := (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h
  exact ht

theorem observable_mass_identification
    {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (U V : I→ℝ) (U' V' : J→ℝ) (hV : ∀ i, 0≤V i) (hV' : ∀ i, 0≤V' i)
    (z : ℝ) (lam : ℕ→ℝ) (hl : ∀ n, 0≤lam n) (hmono : Antitone lam) (hlim : Tendsto lam atTop (𝓝 0))
    (hObs : ∀ n, projectionCurve μ U V (lam n) z=projectionCurve ν U' V' (lam n) z) :
    μ {i | U i<z}=ν {i | U' i<z} := by
  have h1 := observable_mass_limit μ U V lam z hl hmono hlim hV
  have h2 := observable_mass_limit ν U' V' lam z hl hmono hlim hV'
  have he : (fun n=>projectionCurve μ U V (lam n) z)=(fun n=>projectionCurve ν U' V' (lam n) z) := funext hObs
  rw [← he] at h2
  have hh := tendsto_nhds_unique h1 h2
  have h := congrArg ENNReal.ofReal hh
  rwa [ENNReal.ofReal_toReal (measure_ne_top μ _),ENNReal.ofReal_toReal (measure_ne_top ν _)] at h

theorem observable_all_moments
    {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (U V : I→ℝ) (U' V' : J→ℝ)
    (hU : Measurable U) (hVm : Measurable V) (hU' : Measurable U') (hVm' : Measurable V')
    (hV : ∀ i, 0≤V i ∧ V i≤U i) (hV' : ∀ i, 0≤V' i ∧ V' i≤U' i)
    (k : ℕ) (z : ℝ) (hz : 0≤z ∧ z≤1) (lam : ℕ→ℝ)
    (hl : ∀ n, 0<lam n) (hmono : Antitone lam) (hlim : Tendsto lam atTop (𝓝 0))
    (hObs : ∀ n t, 0≤t → t≤1 → projectionCurve μ U V (lam n) t=projectionCurve ν U' V' (lam n) t) :
    (∫ i, (if U i<z then (V i)^k else 0) ∂μ)=
      (∫ i, (if U' i<z then (V' i)^k else 0) ∂ν) := by
  by_cases hk : k=0
  · subst k
    simp only [pow_zero]
    have h1 : (fun i => if U i<z then (1:ℝ) else 0)={i | U i<z}.indicator (fun _=>1) := by
      funext i
      by_cases h : U i<z
      · have hh : i∈{i | U i<z} := h
        rw [ite_eq_left h,indicator_of_mem hh]
      · have hh : i∉{i | U i<z} := h
        rw [ite_eq_right h,indicator_of_notMem hh]
    have h2 : (fun i => if U' i<z then (1:ℝ) else 0)={i | U' i<z}.indicator (fun _=>1) := by
      funext i
      by_cases h : U' i<z
      · have hh : i∈{i | U' i<z} := h
        rw [ite_eq_left h,indicator_of_mem hh]
      · have hh : i∉{i | U' i<z} := h
        rw [ite_eq_right h,indicator_of_notMem hh]
    rw [h1,h2,integral_indicator (measurableSet_lt hU measurable_const),
      integral_indicator (measurableSet_lt hU' measurable_const),setIntegral_const,setIntegral_const]
    have he := observable_mass_identification μ ν U V U' V' (fun i => (hV i).1) (fun i => (hV' i).1) z lam (fun n=>(hl n).le) hmono hlim (fun n=>hObs n z hz.1 hz.2)
    simp [measureReal_def,he]
  · exact observable_curve_moment_identification μ ν U V U' V' hU hVm hU' hVm' hV hV' k hk z hz lam hl hmono hlim hObs

end
end ViramelisIV
#print axioms ViramelisIV.projectionSet_monotone
#print axioms ViramelisIV.projectionSet_union
#print axioms ViramelisIV.observable_mass_limit
#print axioms ViramelisIV.observable_mass_identification
#print axioms ViramelisIV.observable_all_moments
