module
public import CriticalCostRatioContinuous
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem article_critical_cost_C1 (q η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hη : 0<η) :
    ContDiffOn ℝ 1 (fun c=>shootingCriticalParameter q c η) (Ioo 0 (height q)) := by
  let S:= Ioo (0:ℝ) (height q)
  have hex (z : ℝ) : ∃ (x m E : ℝ→ℝ) (Ik Ic : ℝ),z∈S → criticalCostIntegralData q z η x m E Ik Ic := by
    by_cases hz : z∈S
    · obtain ⟨x,m,E,Ik,Ic,hh⟩ := article_critical_cost_data_exists q z η hq hq1 hz.1 hz.2 hη
      exact ⟨x,m,E,Ik,Ic,fun _=>hh⟩
    · exact ⟨0,0,0,0,0,fun h=>False.elim (hz h)⟩
  choose x m E Ik Ic hdata using hex
  have hDeriv (z : ℝ) (hz : z∈S) : HasDerivAt (fun c=>shootingCriticalParameter q c η) (Ic z/Ik z) z :=
    (hdata z hz).2.2.2.2.2.2.2.2
  have hc : ContinuousOn (fun z=>Ic z/Ik z) S := by
    intro z hz
    obtain ⟨hk,hc⟩ := critical_cost_integrals_continuous x m E Ik Ic q z η hq hq1 hz.1 hz.2 hη hdata
    exact (hc.div hk ((hdata z hz).2.2.2.2.1.ne')).continuousWithinAt
  apply (contDiffOn_one_iff_derivWithin (isOpen_Ioo.uniqueDiffOn : UniqueDiffOn ℝ S)).mpr
  refine ⟨fun z hz=>(hDeriv z hz).differentiableAt.differentiableWithinAt,?_⟩
  apply hc.congr
  intro z hz
  exact (hDeriv z hz).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hz)

end
end ViramelisIV
#print axioms ViramelisIV.article_critical_cost_C1