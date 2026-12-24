module
public import MeasureGridGlobal

@[expose] public section

open Set MeasureTheory
namespace ViramelisIV
noncomputable section

theorem physical_option_integrable {I:Type*} [MeasurableSpace I] (μ:Measure I) [IsProbabilityMeasure μ]
    (a c:I→ℝ) (ha:∀ i,0≤a i ∧ a i≤1) (hc:∀ i,0≤c i)
    (ham:Measurable a) (hcm:Measurable c) (t:ℝ) :
    Integrable (fun i=>optionValue ((1+a i)/2) ((1-a i)^2/8-c i) t) μ := by
  let f:=fun i=>optionValue ((1+a i)/2) ((1-a i)^2/8-c i) t
  have hf:Measurable f := by unfold f optionValue; fun_prop
  apply (integrable_const (1/8:ℝ)).mono' hf.aestronglyMeasurable
  filter_upwards with i
  have hh: (1-a i)^2≤1 := by nlinarith [(ha i).1,mul_nonneg (ha i).1 (sub_nonneg.mpr (ha i).2)]
  have h0:0≤f i := by unfold f optionValue; exact le_max_left _ _
  rw [Real.norm_eq_abs,abs_of_nonneg h0]
  unfold f optionValue
  apply max_le (by norm_num)
  nlinarith [hh,hc i,sq_nonneg (t-(1+a i)/2)]

theorem measure_grid_global_physical {I J:Type*} [MeasurableSpace I] [Fintype J] (μ:Measure I) [IsProbabilityMeasure μ]
    (a c:I→ℝ) (ha:∀ i,0≤a i ∧ a i≤1) (hc:∀ i,0≤c i)
    (ham:Measurable a) (hcm:Measurable c) (grid:J→ℝ) (H M:ℝ)
    (hgrid:∀ j,measureOptionValue μ (fun i=>(1+a i)/2) (fun i=>(1-a i)^2/8-c i) (grid j)≤M)
    (hmid:∃ j,grid j=1/2)
    (hcover:∀ m:ℝ,1/2≤m → m≤1 → ∃ j k,grid j≤m ∧ m≤grid k ∧ grid j<grid k ∧ grid k-grid j≤H) :
    ∀ m:ℝ,0≤m → m≤1 → measureOptionValue μ (fun i=>(1+a i)/2) (fun i=>(1-a i)^2/8-c i) m≤M+H^2/8 := by
  exact measure_grid_global μ a c (fun i=>(ha i).1) grid H M
    (physical_option_integrable μ a c ha hc ham hcm) hgrid hmid hcover

end
end ViramelisIV
#print axioms ViramelisIV.physical_option_integrable
#print axioms ViramelisIV.measure_grid_global_physical
