module
public import SmoothContractionIFT

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem smooth_parameter_fixed_point_of_local_lipschitz (G : E×F→F) (Y : E→F) (p : E)
    (hCD : ContDiffAt ℝ (⊤:ℕ∞) G (p,Y p))
    (hcont : ContinuousAt Y p) (L:ℝ≥0) (hL : (L:ℝ)<1)
    (S : Set F) (hS : S∈𝓝 (Y p))
    (hLip : LipschitzOnWith L (fun y=>G (p,y)) S)
    (hfix : ∀ᶠ q in 𝓝 p,G (q,Y q)=Y q) :
    ContDiffAt ℝ (⊤:ℕ∞) Y p := by
  have hd : HasFDerivAt G (fderiv ℝ G (p,Y p)) (p,Y p) :=
    (hCD.differentiableAt (by norm_num)).hasFDerivAt
  have hp : HasFDerivAt (fun y:F=>(p,y)) (ContinuousLinearMap.inr ℝ E F) (Y p) := by
    have heq : ContinuousLinearMap.inr ℝ E F = ContinuousLinearMap.prod (0:F→L[ℝ] E) (ContinuousLinearMap.id ℝ F) := by
      ext z <;> simp
    rw [heq]
    exact (hasFDerivAt_const p (Y p)).prodMk (hasFDerivAt_id (Y p))
  have he := (hd.comp (Y p) hp).fderiv
  have hnorm := norm_fderiv_le_of_lipschitzOn (𝕜:=ℝ) hS hLip
  change fderiv ℝ (fun y:F=>G (p,y)) (Y p) = (fderiv ℝ G (p,Y p)).comp (ContinuousLinearMap.inr ℝ E F) at he
  rw [he] at hnorm
  exact smooth_parameter_fixed_point G Y p hCD hcont (lt_of_le_of_lt hnorm hL) hfix

end
end ViramelisIV
#print axioms ViramelisIV.smooth_parameter_fixed_point_of_local_lipschitz
