module
public import TripleContractingBox
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem regular_parameter_box_compact (ρ ε a b : ℝ) :
    IsCompact (regularParameterBox ρ ε a b) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem triple_parameter_bound (F : ℝ×ℝ×ℝ→ℝ) (ρ ε a b : ℝ)
    (hCD : ∀ z∈regularParameterBox ρ ε a b,ContDiffAt ℝ 1 F z) :
    ∃ L≥0,∀ p∈Icc (-ρ) ρ,∀ q∈Icc (-ρ) ρ,∀ u∈Icc 0 ε,∀ y∈Icc a b,
      |F (q,u,y)-F (p,u,y)|≤L*|q-p| := by
  let Q:=regularParameterBox ρ ε a b
  let P:=fun z:ℝ×ℝ×ℝ=>partialP F z.1 z.2.1 z.2.2
  have hc : ContinuousOn P Q := fun z hz=>(triple_parameter_partial_continuousAt F z.1 z.2.1 z.2.2 (hCD z hz)).continuousWithinAt
  have hbdd := ((regular_parameter_box_compact ρ ε a b).image_of_continuousOn hc.abs).bddAbove
  obtain ⟨L,hL⟩ := hbdd
  let L':=max L 0
  refine ⟨L',le_max_right _ _,?_⟩
  intro p hp q hq u hu y hy
  have hD (v : ℝ) (hv : v∈uIcc p q) := triple_parameter_derivative F v u y (hCD (v,u,y) ⟨uIcc_subset_Icc hp hq hv,hu,hy⟩)
  have hc' : ContinuousOn (fun v=>F (v,u,y)) (uIcc p q) := fun v hv=>(hD v hv).continuousAt.continuousWithinAt
  have hbound : ∀ v∈uIcc p q,|partialP F v u y-0|≤L' := by
    intro v hv
    rw [sub_zero]
    exact le_trans (hL ⟨(v,u,y),⟨uIcc_subset_Icc hp hq hv,hu,hy⟩,rfl⟩) (le_max_left _ _)
  have hh := scalar_uniform_first_order_remainder (fun v=>F (v,u,y)) (fun v=>partialP F v u y) p q 0 L' (le_max_right _ _) hc' hD hbound
  simpa only [zero_mul,sub_zero] using hh

theorem uIcc_distance_left (p q v : ℝ) (hv : v∈uIcc p q) :
    |v-p|≤|q-p| := by
  rcases le_total p q with h|h
  · rw [uIcc_of_le h] at hv
    rw [abs_of_nonneg (sub_nonneg.mpr hv.1),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hv.2]
  · rw [uIcc_of_ge h] at hv
    rw [abs_of_nonpos (sub_nonpos.mpr hv.2),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hv.1]

theorem triple_uniform_remainder (F : ℝ×ℝ×ℝ→ℝ) (ρ ε a b : ℝ)
    (hCD : ∀ z∈regularParameterBox ρ ε a b,ContDiffAt ℝ 1 F z) :
    ∀ e>0,∃ δ>0,∀ p∈Icc (-ρ) ρ,∀ q∈Icc (-ρ) ρ,∀ u∈Icc 0 ε,∀ y∈Icc a b,∀ z∈Icc a b,
      |q-p|<δ → |z-y|<δ →
      |F (q,u,z)-F (p,u,y)-(partialP F p u y*(q-p)+partialY F p u y*(z-y))|≤e*(|q-p|+|z-y|) := by
  intro e he
  let Q:=regularParameterBox ρ ε a b
  let P:=fun z:ℝ×ℝ×ℝ=>partialP F z.1 z.2.1 z.2.2
  let D:=fun z:ℝ×ℝ×ℝ=>partialY F z.1 z.2.1 z.2.2
  have hcP : ContinuousOn P Q := fun z hz=>(triple_parameter_partial_continuousAt F z.1 z.2.1 z.2.2 (hCD z hz)).continuousWithinAt
  have hcD : ContinuousOn D Q := fun z hz=>(triple_height_partial_continuousAt F z.1 z.2.1 z.2.2 (hCD z hz)).continuousWithinAt
  obtain ⟨dp,hdp,hpB⟩ := Metric.uniformContinuousOn_iff.mp ((regular_parameter_box_compact ρ ε a b).uniformContinuousOn_of_continuous hcP) e he
  obtain ⟨dy,hdy,hyB⟩ := Metric.uniformContinuousOn_iff.mp ((regular_parameter_box_compact ρ ε a b).uniformContinuousOn_of_continuous hcD) e he
  let δ:=min dp dy
  refine ⟨δ,lt_min hdp hdy,?_⟩
  intro p hp q hq u hu y hy z hz hpq hyz
  have hpD (v : ℝ) (hv : v∈uIcc p q) :=
    triple_parameter_derivative F v u z (hCD (v,u,z) ⟨uIcc_subset_Icc hp hq hv,hu,hz⟩)
  have hyD (v : ℝ) (hv : v∈uIcc y z) :=
    triple_height_derivative F p u v (hCD (p,u,v) ⟨hp,hu,uIcc_subset_Icc hy hz hv⟩)
  have hpc : ∀ v∈uIcc p q,|partialP F v u z-partialP F p u y|≤e := by
    intro v hv
    have hh := hpB (v,u,z) ⟨uIcc_subset_Icc hp hq hv,hu,hz⟩ (p,u,y) ⟨hp,hu,hy⟩ (by
      rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,dist_self,Real.dist_eq,max_eq_right (abs_nonneg (z-y)),max_lt_iff]
      exact ⟨lt_of_le_of_lt (uIcc_distance_left p q v hv) (lt_of_lt_of_le hpq (min_le_left _ _)),lt_of_lt_of_le hyz (min_le_left _ _)⟩)
    rw [Real.dist_eq] at hh
    exact hh.le
  have hyc : ∀ v∈uIcc y z,|partialY F p u v-partialY F p u y|≤e := by
    intro v hv
    have hh := hyB (p,u,v) ⟨hp,hu,uIcc_subset_Icc hy hz hv⟩ (p,u,y) ⟨hp,hu,hy⟩ (by
      simp only [Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,max_eq_right (abs_nonneg (v-y))]
      exact lt_of_le_of_lt (uIcc_distance_left y z v hv) (lt_of_lt_of_le hyz (min_le_right _ _)))
    rw [Real.dist_eq] at hh
    exact hh.le
  exact two_coordinate_remainder (fun p y=>F (p,u,y)) (fun p y=>partialP F p u y) (fun p y=>partialY F p u y) p q y z e he.le
    (fun v hv=>(hpD v hv).continuousAt.continuousWithinAt) (fun v hv=>(hyD v hv).continuousAt.continuousWithinAt)
    hpD hyD hpc hyc

end
end ViramelisIV
#print axioms ViramelisIV.regular_parameter_box_compact
#print axioms ViramelisIV.triple_parameter_bound
#print axioms ViramelisIV.uIcc_distance_left
#print axioms ViramelisIV.triple_uniform_remainder
