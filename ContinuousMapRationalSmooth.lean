module
public import SmoothContractionIFT
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompactSpace K] in
theorem continuous_map_inverse_apply (f : C(K,ℝ)) (hf : ∀ t,f t≠0) (t : K) :
    Ring.inverse f t=(f t)⁻¹ := by
  have hu : IsUnit f := (ContinuousMap.isUnit_iff_forall_ne_zero f).mpr hf
  have hh := DFunLike.congr_fun (Ring.mul_inverse_cancel f hu) t
  change f t*Ring.inverse f t=1 at hh
  calc
    _ = (f t*Ring.inverse f t)/(f t) := by field_simp [hf t]
    _ = _ := by rw [hh,one_div]

theorem continuous_map_rational_inverse_smooth (f : E→C(K,ℝ)) (p : E)
    (hCD : ContDiffAt ℝ (⊤:ℕ∞) f p)
    (hf : ∀ t,f p t≠0) :
    ContDiffAt ℝ (⊤:ℕ∞) (fun q=>Ring.inverse (f q)) p := by
  have hu : IsUnit (f p) := (ContinuousMap.isUnit_iff_forall_ne_zero (f p)).mpr hf
  have hh : ContDiffAt ℝ (⊤:ℕ∞) Ring.inverse (f p) := by
    rw [←hu.unit_spec]
    exact contDiffAt_ringInverse ℝ hu.unit
  exact hh.comp p hCD

end
end ViramelisIV
#print axioms ViramelisIV.continuous_map_inverse_apply
#print axioms ViramelisIV.continuous_map_rational_inverse_smooth
