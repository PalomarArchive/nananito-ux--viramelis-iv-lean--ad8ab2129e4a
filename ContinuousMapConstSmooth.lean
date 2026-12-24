module
public import ContinuousMapRationalSmooth

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]

def continuousMapConstLinear : ℝ→ₗ[ℝ] C(K,ℝ) where
  toFun := ContinuousMap.const K
  map_add' x y := by ext t; rfl
  map_smul' c x := by ext t; rfl

def continuousMapConstCLM : ℝ→L[ℝ] C(K,ℝ) :=
  (continuousMapConstLinear (K:=K)).mkContinuous 1 (by
    intro x
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖x‖≤1*‖x‖
    simp)

theorem continuous_map_const_lift_smooth (f : E→ℝ) (p : E)
    (hCD : ContDiffAt ℝ (⊤:ℕ∞) f p) :
    ContDiffAt ℝ (⊤:ℕ∞) (fun q=>ContinuousMap.const K (f q)) p :=
  ((continuousMapConstCLM (K:=K)).contDiff.contDiffAt).comp p hCD

end
end ViramelisIV
#print axioms ViramelisIV.continuous_map_const_lift_smooth
