module
public import MeasureExtensions
public import OptionSharp

@[expose] public section

open Set MeasureTheory
namespace ViramelisIV
noncomputable section

theorem measure_group_bound {I:Type*} [MeasurableSpace I] (μ:Measure I) [IsProbabilityMeasure μ]
    (s:I→ℝ) (g α:ℝ) (hg:0≤g) (hs:∀ i,0≤s i) (hsm:Measurable s)
    (hpoint:∀ i,α*effortDemand g (s i)≤restoredDemand g (s i)) :
    let d:=(∫ i,effortDemand g (s i) ∂μ)/2
    let e:=(∫ i,restoredDemand g (s i) ∂μ)/2
    0≤d ∧ d≤g/2 ∧ α*d≤e := by
  let D:=fun i=>effortDemand g (s i)
  let E:=fun i=>restoredDemand g (s i)
  have hD:Measurable D := by unfold D effortDemand; exact measurable_const.max (measurable_const.sub hsm)
  have hE:Measurable E := by unfold E restoredDemand; exact measurable_const.min (measurable_const.max (measurable_const.sub hsm))
  have hD0:∀ i,0≤D i := fun i=>(demand_range _ _ hg (hs i)).1
  have hDg:∀ i,D i≤g := fun i=>(demand_range _ _ hg (hs i)).2
  have hE0:∀ i,0≤E i := by intro i; unfold E restoredDemand; exact le_min (by norm_num) (le_max_left _ _)
  have hE1:∀ i,E i≤1 := by intro i; unfold E restoredDemand; exact min_le_left _ _
  have hDI:Integrable D μ := (integrable_const g).mono' hD.aestronglyMeasurable
    (Filter.Eventually.of_forall fun i=>by rw [Real.norm_eq_abs,abs_of_nonneg (hD0 i)]; exact hDg i)
  have hEI:Integrable E μ := (integrable_const (1:ℝ)).mono' hE.aestronglyMeasurable
    (Filter.Eventually.of_forall fun i=>by rw [Real.norm_eq_abs,abs_of_nonneg (hE0 i)]; exact hE1 i)
  have hd0:0≤∫ i,D i ∂μ := integral_nonneg hD0
  have hdg:(∫ i,D i ∂μ)≤g := by
    calc
      _ ≤ ∫ _ : I,g ∂μ := integral_mono hDI (integrable_const _) hDg
      _ = g := by simp
  have hde:α*(∫ i,D i ∂μ)≤∫ i,E i ∂μ := by
    rw [←integral_const_mul]
    exact integral_mono (hDI.const_mul _) hEI hpoint
  dsimp
  exact ⟨by linarith,by linarith,by linarith only [hde]⟩

theorem measure_restoration_envelope {I J:Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ:Measure I) (ν:Measure J) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s1:I→ℝ) (s2:J→ℝ) (hs1:∀ i,0≤s1 i) (hs2:∀ j,0≤s2 j)
    (hm1:Measurable s1) (hm2:Measurable s2) :
    let d1:=(∫ i,effortDemand (7/16) (s1 i) ∂μ)/2
    let d2:=(∫ j,effortDemand (19/80) (s2 j) ∂ν)/2
    let e1:=(∫ i,restoredDemand (7/16) (s1 i) ∂μ)/2
    let e2:=(∫ j,restoredDemand (19/80) (s2 j) ∂ν)/2
    0≤d1+d2 ∧ d1+d2≤27/80 ∧ restorationBound (d1+d2)≤e1+e2 := by
  dsimp
  have h1:=measure_group_bound μ s1 (7/16) (16/7) (by norm_num) hs1 hm1 (fun i=>perfect_cue_restoration _ (hs1 i))
  have h2:=measure_group_bound ν s2 (19/80) 4 (by norm_num) hs2 hm2 (fun j=>imperfect_cue_restoration _ (hs2 j))
  dsimp at h1 h2
  apply restoration_envelope
  · exact ⟨h1.1,by linarith [h1.2.1]⟩
  · exact ⟨h2.1,by linarith [h2.2.1]⟩
  · exact h1.2.2
  · exact h2.2.2

end
end ViramelisIV
#print axioms ViramelisIV.measure_group_bound
#print axioms ViramelisIV.measure_restoration_envelope
