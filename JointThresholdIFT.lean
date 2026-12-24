module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JointFullSeparationC1
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem real_clm_invertible_of_nonzero_one (M : ℝ→L[ℝ] ℝ) (h : M 1≠0) : M.IsInvertible := by
  let c:=M 1
  have hc : c≠0 := h
  have hm (x : ℝ) : M x=x*c := by
    calc M x=M (x • (1:ℝ)) := by simp
         _=x*c := by rw [map_smul]; rfl
  let N := c⁻¹ • (ContinuousLinearMap.id ℝ ℝ)
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=N)
  · apply ContinuousLinearMap.ext
    intro x
    change M (c⁻¹*x)=x
    rw [hm]
    field_simp
  · apply ContinuousLinearMap.ext
    intro x
    change c⁻¹*M x=x
    rw [hm]
    field_simp

def fullParamJoin (z : CriticalParams×ℝ) : ShootingFullParams :=
  (z.1.1,z.1.2.1,z.1.2.2,z.2)

theorem full_parameter_implicit_root_C1 (J : ShootingFullParams→ℝ) (kfun : CriticalParams→ℝ)
    (p : CriticalParams) (k : ℝ)
    (hk : kfun p=k) (hcont : ContinuousAt kfun p)
    (hCD : ContDiffAt ℝ 1 J (fullParamJoin (p,k)))
    (hder : deriv (fun j=>J (fullParamJoin (p,j))) k≠0)
    (hroot : ∀ᶠ q in 𝓝 p,J (fullParamJoin (q,kfun q))=J (fullParamJoin (p,k))) :
    ContDiffAt ℝ 1 kfun p := by
  let G:=fun z:CriticalParams×ℝ=>J (fullParamJoin z)
  have hjoin : ContDiffAt ℝ 1 fullParamJoin (p,k) := by unfold fullParamJoin; fun_prop
  have hG : ContDiffAt ℝ 1 G (p,k) := hCD.comp (p,k) hjoin
  have hg : HasFDerivAt G (fderiv ℝ G (p,k)) (p,k) := (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hh : HasDerivAt (fun j:ℝ=>(p,j)) ((0:CriticalParams),1) k := (hasDerivAt_const k p).prodMk (hasDerivAt_id k)
  have hpart:=hg.comp_hasDerivAt k hh
  have hpartial : (fderiv ℝ G (p,k)) ((0:CriticalParams),1)≠0 := by
    have he : deriv (fun j=>J (fullParamJoin (p,j))) k=(fderiv ℝ G (p,k)) ((0:CriticalParams),1) := hpart.deriv
    rwa [←he]
  have hinv : ((fderiv ℝ G (p,k)).comp (ContinuousLinearMap.inr ℝ CriticalParams ℝ)).IsInvertible :=
    real_clm_invertible_of_nonzero_one _ hpartial
  let ψ:=hG.implicitFunction (by norm_num) hinv
  have hψ : ContDiffAt ℝ 1 ψ p := hG.contDiffAt_implicitFunction (by norm_num) hinv
  have hlocal := hG.eventually_apply_eq_iff_implicitFunction (by norm_num : (1:WithTop ℕ∞) ≠ 0) hinv
  have hgraph : Tendsto (fun q:CriticalParams=>(q,kfun q)) (𝓝 p) (𝓝 (p,k)) := by
    rw [←hk]
    exact tendsto_id.prodMk_nhds hcont.tendsto
  have heq : kfun=ᶠ[𝓝 p] ψ := by
    filter_upwards [hgraph.eventually hlocal,hroot] with q hq hroot'
    exact (hq.mp hroot').symm
  exact hψ.congr_of_eventuallyEq heq

end
end ViramelisIV
#print axioms ViramelisIV.real_clm_invertible_of_nonzero_one
#print axioms ViramelisIV.full_parameter_implicit_root_C1
