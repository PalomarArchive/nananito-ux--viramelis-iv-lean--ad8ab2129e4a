module
public import MeasureExtensions
public import OptionSharp

@[expose] public section

open Set MeasureTheory
namespace ViramelisIV
noncomputable section

theorem measure_grid_global {I J:Type*} [MeasurableSpace I] [Fintype J] (μ:Measure I) [IsProbabilityMeasure μ]
    (a c:I→ℝ) (ha:∀ i,0≤a i) (grid:J→ℝ) (H M:ℝ)
    (hi:∀ t,Integrable (fun i=>optionValue ((1+a i)/2) ((1-a i)^2/8-c i) t) μ)
    (hgrid:∀ j,measureOptionValue μ (fun i=>(1+a i)/2) (fun i=>(1-a i)^2/8-c i) (grid j)≤M)
    (hmid:∃ j,grid j=1/2)
    (hcover:∀ m:ℝ,1/2≤m → m≤1 → ∃ j k,grid j≤m ∧ m≤grid k ∧ grid j<grid k ∧ grid k-grid j≤H) :
    ∀ m:ℝ,0≤m → m≤1 → measureOptionValue μ (fun i=>(1+a i)/2) (fun i=>(1-a i)^2/8-c i) m≤M+H^2/8 := by
  intro m hm0 hm1
  by_cases hm:m≤1/2
  · obtain ⟨j,hj⟩:=hmid
    have hh:=hgrid j
    rw [hj] at hh
    have hmono:measureOptionValue μ (fun i=>(1+a i)/2) (fun i=>(1-a i)^2/8-c i) m≤
      measureOptionValue μ (fun i=>(1+a i)/2) (fun i=>(1-a i)^2/8-c i) (1/2) := by
      unfold measureOptionValue
      exact integral_mono (hi _) (hi _) (fun i=>linked_option_monotone_left (a i) (c i) m (1/2) (ha i) hm0 hm le_rfl)
    linarith [sq_nonneg H]
  · obtain ⟨j,k,hj,hk,hjk,hH⟩:=hcover m (le_of_not_ge hm) hm1
    exact measure_option_grid_bound μ _ _ _ _ _ H M hj hk hjk hH hi (hgrid j) (hgrid k)

theorem sharp_grid_gap (d e:ℝ) (hd:1/2≤d) (he:e≤1) (hde:d<e) :
    ∃ a c:ℝ,0≤a ∧ a≤1 ∧ 0≤c ∧
      optionValue ((1+a)/2) ((1-a)^2/8-c) ((d+e)/2)=(e-d)^2/8 ∧
      ∀ m:ℝ,m≤d ∨ e≤m → optionValue ((1+a)/2) ((1-a)^2/8-c) m=0 := by
  let b:=(d+e)/2
  let a:=2*b-1
  let c:=(1-a)^2/8-(e-d)^2/8
  have hh:=sharp_grid_type_cost d e hd he hde
  dsimp at hh
  have hab:(1+a)/2=b := by unfold a; ring
  have hc:(1-a)^2/8-c=(e-d)^2/8 := by unfold c; ring
  refine ⟨a,c,hh.1,hh.2.1,hh.2.2.1,?_,?_⟩
  · rw [hab]
    exact hh.2.2.2
  · intro m hm
    rw [hab,hc]
    exact sharp_grid_zero_outside d e m hde.le hm

end
end ViramelisIV
#print axioms ViramelisIV.measure_grid_global
#print axioms ViramelisIV.sharp_grid_gap
