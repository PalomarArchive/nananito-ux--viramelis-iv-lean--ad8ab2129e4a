module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JointThresholdIFT

@[expose] public section

open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
theorem full_parameter_implicit_root_smooth (J : ShootingFullParams→ℝ) (kfun : CriticalParams→ℝ)
    (p : CriticalParams) (k : ℝ)
    (hk : kfun p=k) (hcont : ContinuousAt kfun p)
    (hCD : ContDiffAt ℝ (⊤ : ℕ∞) J (fullParamJoin (p,k)))
    (hder : deriv (fun j=>J (fullParamJoin (p,j))) k≠0)
    (hroot : ∀ᶠ q in 𝓝 p,J (fullParamJoin (q,kfun q))=J (fullParamJoin (p,k))) :
    ContDiffAt ℝ (⊤ : ℕ∞) kfun p := by
  let G:=fun z:CriticalParams×ℝ=>J (fullParamJoin z)
  have hjoin : ContDiffAt ℝ (⊤ : ℕ∞) fullParamJoin (p,k) := by unfold fullParamJoin; fun_prop
  have hG : ContDiffAt ℝ (⊤ : ℕ∞) G (p,k) := hCD.comp (p,k) hjoin
  have hg : HasFDerivAt G (fderiv ℝ G (p,k)) (p,k) := (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hh : HasDerivAt (fun j:ℝ=>(p,j)) ((0:CriticalParams),1) k := (hasDerivAt_const k p).prodMk (hasDerivAt_id k)
  have hpart:=hg.comp_hasDerivAt k hh
  have hpartial : (fderiv ℝ G (p,k)) ((0:CriticalParams),1)≠0 := by
    have he : deriv (fun j=>J (fullParamJoin (p,j))) k=(fderiv ℝ G (p,k)) ((0:CriticalParams),1) := hpart.deriv
    rwa [←he]
  have hinv : ((fderiv ℝ G (p,k)).comp (ContinuousLinearMap.inr ℝ CriticalParams ℝ)).IsInvertible :=
    real_clm_invertible_of_nonzero_one _ hpartial
  let ψ:=hG.implicitFunction (by norm_num) hinv
  have hψ : ContDiffAt ℝ (⊤ : ℕ∞) ψ p := hG.contDiffAt_implicitFunction (by norm_num) hinv
  have hlocal := hG.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
  have hgraph : Tendsto (fun q:CriticalParams=>(q,kfun q)) (𝓝 p) (𝓝 (p,k)) := by
    rw [←hk]
    exact tendsto_id.prodMk_nhds hcont.tendsto
  have heq : kfun=ᶠ[𝓝 p] ψ := by
    filter_upwards [hgraph.eventually hlocal,hroot] with q hq hroot'
    exact (hq.mp hroot').symm
  exact hψ.congr_of_eventuallyEq heq

end
end ViramelisIV
#print axioms ViramelisIV.full_parameter_implicit_root_smooth
