module
public import ObservableRectangles
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section


open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ViramelisIV
noncomputable section

def jointResponsiveLaw {I : Type*} [MeasurableSpace I] (μ : Measure I) (U V : I→ℝ) : Measure (ℝ×ℝ) :=
  Measure.map (fun i=>(U i,V i)) (μ.restrict {i | U i<1})

def firstRectangleLaw {I : Type*} [MeasurableSpace I] (μ : Measure I) (U V : I→ℝ) (B : Set ℝ) : Measure ℝ :=
  Measure.map U (μ.restrict {i | U i<1 ∧ V i∈B})

theorem first_rectangle_apply {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (U V : I→ℝ) (hU : Measurable U) (A B : Set ℝ) (hA : MeasurableSet A) :
    firstRectangleLaw μ U V B A=μ {i | U i∈A ∧ U i<1 ∧ V i∈B} := by
  unfold firstRectangleLaw
  rw [Measure.map_apply hU hA,Measure.restrict_apply (hU hA)]
  rfl

theorem joint_rectangle_apply {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (U V : I→ℝ) (hU : Measurable U) (hVm : Measurable V) (A B : Set ℝ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    jointResponsiveLaw μ U V (A×ˢB)=firstRectangleLaw μ U V B A := by
  rw [first_rectangle_apply μ U V hU A B hA]
  unfold jointResponsiveLaw
  have hp : Measurable (fun i=>(U i,V i)) := hU.prodMk hVm
  rw [Measure.map_apply hp (hA.prod hB),Measure.restrict_apply (hp (hA.prod hB))]
  congr 1
  ext i
  simp only [mem_inter_iff,mem_preimage,mem_prod,mem_ofPred_eq]
  tauto

theorem first_rectangle_law_eq
    {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (U V : I→ℝ) (U' V' : J→ℝ)
    (hU : Measurable U) (hVm : Measurable V) (hU' : Measurable U') (hVm' : Measurable V')
    (hV : ∀ i, 0≤V i ∧ V i≤U i) (hV' : ∀ i, 0≤V' i ∧ V' i≤U' i)
    (lam : ℕ→ℝ) (hl : ∀ n, 0<lam n) (hmono : Antitone lam) (hlim : Tendsto lam atTop (𝓝 0))
    (hObs : ∀ n t, 0≤t → t≤1 → projectionCurve μ U V (lam n) t=projectionCurve ν U' V' (lam n) t)
    (B : Set ℝ) (hB : MeasurableSet B) :
    firstRectangleLaw μ U V B=firstRectangleLaw ν U' V' B := by
  let μB := firstRectangleLaw μ U V B
  let νB := firstRectangleLaw ν U' V' B
  have : IsFiniteMeasure μB := by unfold μB firstRectangleLaw; infer_instance
  have : IsFiniteMeasure νB := by unfold νB firstRectangleLaw; infer_instance
  have hrect := fun z hz => observable_rectangles_eq μ ν U V U' V' hU hVm hU' hVm' hV hV' z hz lam hl hmono hlim hObs B hB
  have hgen : (inferInstance : MeasurableSpace ℝ)=MeasurableSpace.generateFrom (range Iio) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio ℝ)
  have hpi : IsPiSystem (range (Iio : ℝ→Set ℝ)) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _
    refine ⟨min a b,?_⟩
    ext x
    simp
  have huni : μB univ=νB univ := by
    unfold μB νB
    rw [first_rectangle_apply μ U V hU _ _ MeasurableSet.univ,first_rectangle_apply ν U' V' hU' _ _ MeasurableSet.univ]
    simp only [mem_univ,true_and]
    exact hrect 1 (by norm_num)
  change μB=νB
  apply ext_of_generate_finite _ hgen hpi ?_ huni
  rintro _ ⟨z,rfl⟩
  unfold μB νB
  rw [first_rectangle_apply μ U V hU _ _ measurableSet_Iio,first_rectangle_apply ν U' V' hU' _ _ measurableSet_Iio]
  by_cases h0 : z≤0
  · have h1 : {i | U i∈Iio z ∧ U i<1 ∧ V i∈B}=∅ := by
      ext i
      simp only [mem_ofPred_eq,mem_Iio,mem_empty_iff_false,iff_false]
      intro h
      linarith [h.1,(hV i).1,(hV i).2]
    have h2 : {i | U' i∈Iio z ∧ U' i<1 ∧ V' i∈B}=∅ := by
      ext i
      simp only [mem_ofPred_eq,mem_Iio,mem_empty_iff_false,iff_false]
      intro h
      linarith [h.1,(hV' i).1,(hV' i).2]
    rw [h1,h2,measure_empty,measure_empty]
  · have hm : 0≤min z 1 := le_min (le_of_not_ge h0) (by norm_num)
    have h1 : {i | U i∈Iio z ∧ U i<1 ∧ V i∈B}={i | U i<min z 1 ∧ V i∈B} := by
      ext i
      simp [lt_min_iff,and_assoc]
    have h2 : {i | U' i∈Iio z ∧ U' i<1 ∧ V' i∈B}={i | U' i<min z 1 ∧ V' i∈B} := by
      ext i
      simp [lt_min_iff,and_assoc]
    rw [h1,h2]
    exact hrect (min z 1) ⟨hm,min_le_right _ _⟩

theorem observable_joint_law_identification
    {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (U V : I→ℝ) (U' V' : J→ℝ)
    (hU : Measurable U) (hVm : Measurable V) (hU' : Measurable U') (hVm' : Measurable V')
    (hV : ∀ i, 0≤V i ∧ V i≤U i) (hV' : ∀ i, 0≤V' i ∧ V' i≤U' i)
    (lam : ℕ→ℝ) (hl : ∀ n, 0<lam n) (hmono : Antitone lam) (hlim : Tendsto lam atTop (𝓝 0))
    (hObs : ∀ n t, 0≤t → t≤1 → projectionCurve μ U V (lam n) t=projectionCurve ν U' V' (lam n) t) :
    jointResponsiveLaw μ U V=jointResponsiveLaw ν U' V' := by
  let A := jointResponsiveLaw μ U V
  let B := jointResponsiveLaw ν U' V'
  have : IsFiniteMeasure A := by unfold A jointResponsiveLaw; infer_instance
  have : IsFiniteMeasure B := by unfold B jointResponsiveLaw; infer_instance
  have he : ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t → A (s×ˢt)=B (s×ˢt) := by
    intro s t hs ht
    unfold A B
    rw [joint_rectangle_apply μ U V hU hVm s t hs ht,joint_rectangle_apply ν U' V' hU' hVm' s t hs ht,
      first_rectangle_law_eq μ ν U V U' V' hU hVm hU' hVm' hV hV' lam hl hmono hlim hObs t ht]
  have huni : A univ=B univ := by
    simpa only [univ_prod_univ] using he univ univ MeasurableSet.univ MeasurableSet.univ
  change A=B
  apply ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ huni
  rintro _ ⟨s,hs,t,ht,rfl⟩
  exact he s t hs ht

end
end ViramelisIV
#print axioms ViramelisIV.first_rectangle_apply
#print axioms ViramelisIV.joint_rectangle_apply
#print axioms ViramelisIV.first_rectangle_law_eq
#print axioms ViramelisIV.observable_joint_law_identification
