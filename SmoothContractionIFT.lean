module
public import JointThresholdSmoothIFT
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem contraction_clm_complement_invertible (K : F→L[ℝ] F) (hK : ‖K‖<1) :
    (ContinuousLinearMap.id ℝ F-K).IsInvertible := by
  let u := Units.oneSub K hK
  have hu : (u : F→L[ℝ] F)=1-K := rfl
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := ↑u⁻¹)
  · change (1-K)*(↑u⁻¹ : F→L[ℝ] F)=1
    rw [←hu]
    exact u.mul_inv
  · change (↑u⁻¹ : F→L[ℝ] F)*(1-K)=1
    rw [←hu]
    exact u.inv_mul

theorem smooth_parameter_fixed_point (G : E×F→F) (Y : E→F) (p : E)
    (hCD : ContDiffAt ℝ (⊤:ℕ∞) G (p,Y p))
    (hcont : ContinuousAt Y p)
    (hcontract : ‖(fderiv ℝ G (p,Y p)).comp (ContinuousLinearMap.inr ℝ E F)‖<1)
    (hfix : ∀ᶠ q in 𝓝 p,G (q,Y q)=Y q) :
    ContDiffAt ℝ (⊤:ℕ∞) Y p := by
  let H:=fun z:E×F=>z.2-G z
  have hH : ContDiffAt ℝ (⊤:ℕ∞) H (p,Y p) := contDiffAt_snd.sub hCD
  have hf : H (p,Y p)=0 := by
    have hh := Filter.Eventually.self_of_nhds hfix
    unfold H
    rw [hh,sub_self]
  have hder : HasFDerivAt H (ContinuousLinearMap.snd ℝ E F-fderiv ℝ G (p,Y p)) (p,Y p) :=
    hasFDerivAt_snd.sub ((hCD.differentiableAt (by norm_num)).hasFDerivAt)
  have heq : (fderiv ℝ H (p,Y p)).comp (ContinuousLinearMap.inr ℝ E F)=
      ContinuousLinearMap.id ℝ F-(fderiv ℝ G (p,Y p)).comp (ContinuousLinearMap.inr ℝ E F) := by
    rw [hder.fderiv]
    ext z
    rfl
  have hinv : ((fderiv ℝ H (p,Y p)).comp (ContinuousLinearMap.inr ℝ E F)).IsInvertible := by
    rw [heq]
    exact contraction_clm_complement_invertible _ hcontract
  let ψ:=hH.implicitFunction (by norm_num) hinv
  have hψ : ContDiffAt ℝ (⊤:ℕ∞) ψ p := hH.contDiffAt_implicitFunction (by norm_num) hinv
  have hlocal := hH.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
  have hgraph : Tendsto (fun q:E=>(q,Y q)) (𝓝 p) (𝓝 (p,Y p)) := tendsto_id.prodMk_nhds hcont.tendsto
  have he : Y=ᶠ[𝓝 p] ψ := by
    filter_upwards [hgraph.eventually hlocal,hfix] with q hq hq'
    apply (hq.mp _).symm
    rw [hf]
    unfold H
    rw [hq',sub_self]
  exact hψ.congr_of_eventuallyEq he

end
end ViramelisIV
#print axioms ViramelisIV.contraction_clm_complement_invertible
#print axioms ViramelisIV.smooth_parameter_fixed_point
