module
public import ObservableJointLaw

@[expose] public section


open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ViramelisIV
noncomputable section

theorem responsive_law_projection {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (U V : I→ℝ) (hU : Measurable U) (hVm : Measurable V) (hV : ∀ i, 0≤V i)
    (lam z : ℝ) (hl : 0≤lam) (hz : z≤1) :
    jointResponsiveLaw μ U V {uv : ℝ×ℝ | uv.1+lam*uv.2<z}
      = μ {i | U i+lam*V i<z} := by
  unfold jointResponsiveLaw
  have hp : Measurable (fun i=>(U i,V i)) := hU.prodMk hVm
  have hs : MeasurableSet {uv : ℝ×ℝ | uv.1+lam*uv.2<z} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [Measure.map_apply hp hs,Measure.restrict_apply (hp hs)]
  congr 1
  ext i
  simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq]
  constructor
  · exact And.left
  · intro h
    exact ⟨h,by linarith [mul_nonneg hl (hV i)]⟩

theorem invisible_remaining_mass_eq
    {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U V : I→ℝ) (U' V' : J→ℝ) (hU : Measurable U) (hU' : Measurable U')
    (hV : ∀ i, 0≤V i) (hV' : ∀ i, 0≤V' i)
    (lam : ℕ→ℝ) (hl : ∀ n, 0≤lam n) (hmono : Antitone lam) (hlim : Tendsto lam atTop (𝓝 0))
    (hObs : ∀ n, projectionCurve μ U V (lam n) 1=projectionCurve ν U' V' (lam n) 1) :
    μ {i | 1≤U i}=ν {i | 1≤U' i} := by
  have h := observable_mass_identification μ ν U V U' V' hV hV' 1 lam hl hmono hlim hObs
  have h1 : {i | 1≤U i}={i | U i<1}ᶜ := by ext i; simp
  have h2 : {i | 1≤U' i}={i | U' i<1}ᶜ := by ext i; simp
  rw [h1,h2,measure_compl (measurableSet_lt hU measurable_const) (measure_ne_top μ _),
    measure_compl (measurableSet_lt hU' measurable_const) (measure_ne_top ν _),measure_univ,measure_univ,h]

theorem observable_law_iff_curves
    {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (U V : I→ℝ) (U' V' : J→ℝ)
    (hU : Measurable U) (hVm : Measurable V) (hU' : Measurable U') (hVm' : Measurable V')
    (hV : ∀ i, 0≤V i ∧ V i≤U i) (hV' : ∀ i, 0≤V' i ∧ V' i≤U' i)
    (lam : ℕ→ℝ) (hl : ∀ n, 0<lam n) (hmono : Antitone lam) (hlim : Tendsto lam atTop (𝓝 0)) :
    (∀ n t, 0≤t → t≤1 → projectionCurve μ U V (lam n) t=projectionCurve ν U' V' (lam n) t) ↔
      jointResponsiveLaw μ U V=jointResponsiveLaw ν U' V' := by
  constructor
  · exact observable_joint_law_identification μ ν U V U' V' hU hVm hU' hVm' hV hV' lam hl hmono hlim
  · intro H n t ht ht1
    unfold projectionCurve
    rw [← responsive_law_projection μ U V hU hVm (fun i=>(hV i).1) (lam n) t (hl n).le ht1,
        ← responsive_law_projection ν U' V' hU' hVm' (fun i=>(hV' i).1) (lam n) t (hl n).le ht1,H]

end
end ViramelisIV
#print axioms ViramelisIV.responsive_law_projection
#print axioms ViramelisIV.invisible_remaining_mass_eq
#print axioms ViramelisIV.observable_law_iff_curves
