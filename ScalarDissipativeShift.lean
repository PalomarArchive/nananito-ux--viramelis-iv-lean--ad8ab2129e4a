module
public import SaddleSmoothFixedLipschitz

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem scalar_dissipative_shift_lipschitz (F : ℝ→ℝ) (D : ℝ→ℝ) (a b A β : ℝ)
    (hA : β≤A)
    (hd : ∀ y∈Icc a b,HasDerivAt F (D y) y)
    (hbound : ∀ y∈Icc a b,-A≤D y ∧ D y≤ -β) :
    LipschitzOnWith ⟨A-β,sub_nonneg.mpr hA⟩ (fun y=>F y+A*y) (Icc a b) := by
  let G:=fun y=>F y+A*y
  have hD (y : ℝ) (hy : y∈Icc a b) : HasDerivAt G (D y+A) y := by
    have hh := (hd y hy).add ((hasDerivAt_id y).const_mul A)
    simp only [mul_one] at hh
    exact hh
  have hnorm (y : ℝ) (hy : y∈Icc a b) : ‖deriv G y‖≤A-β := by
    rw [(hD y hy).deriv,Real.norm_eq_abs]
    have hh := hbound y hy
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le (f:=G)
    (fun t ht=>(hD t ht).differentiableAt) hnorm hz hy
  change dist (G y) (G z) ≤ (A-β)*dist y z
  simpa only [Real.dist_eq,Real.norm_eq_abs] using h

end
end ViramelisIV
#print axioms ViramelisIV.scalar_dissipative_shift_lipschitz
