module
public import Mathlib.Analysis.ODE.Gronwall
public import JointClampFamily
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem joint_physical_finite_match (F : ShootingFullParams×(ℝ×ℝ)→(ℝ×ℝ)) (p0 : ShootingFullParams)
    (a b T : ℝ) (Y W : ℝ→(ℝ×ℝ)) (hab : a≤b)
    (hCD : ∀ z∈Icc (0:ℝ) 1 ×ˢ Icc a b,ContDiffAt ℝ 1 F (p0,z))
    (hY : ∀ t∈Icc 0 T,Y t∈Icc (0:ℝ) 1 ×ˢ Icc a b ∧ HasDerivAt Y (F (p0,Y t)) t)
    (hW : ∀ t∈Icc 0 T,W t∈Icc (0:ℝ) 1 ×ˢ Icc a b ∧ HasDerivAt W (F (p0,W t)) t)
    (h0 : Y 0=W 0) : ∀ t∈Icc 0 T,Y t=W t := by
  let G:=fun z=>F (p0,z)
  have hc : ContDiffOn ℝ 1 G (Icc (0:ℝ) 1 ×ˢ Icc a b) := by
    intro z hz
    have hh : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>(p0,z)) z := by fun_prop
    exact ((hCD z hz).comp z hh).contDiffWithinAt
  obtain ⟨K,L,hLip,hB⟩:=clampRect_extension G a b hab hc
  let V:=G ∘ clampRect a b
  have hw : ∀ t∈Icc 0 T,HasDerivAt W (V (W t)) t := by
    intro t ht
    simpa only [V,G,Function.comp_apply,clampRect_eq a b (W t) (hW t ht).1] using (hW t ht).2
  have hy : ∀ t∈Icc 0 T,HasDerivAt Y (V (Y t)) t := by
    intro t ht
    simpa only [V,G,Function.comp_apply,clampRect_eq a b (Y t) (hY t ht).1] using (hY t ht).2
  intro t ht
  have hh:=dist_le_of_approx_trajectories_ODE
    (v:=fun _ z=>V z) (f:=Y) (g:=W) (f':=fun t=>V (Y t)) (g':=fun t=>V (W t))
    (a:=0) (b:=T) (K:=K) (εf:=0) (εg:=0) (δ:=0) (fun _=>hLip)
    (fun u hu=>(hy u hu).continuousAt.continuousWithinAt) (fun u hu=>(hy u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt) (fun u hu=>by simp)
    (fun u hu=>(hw u hu).continuousAt.continuousWithinAt) (fun u hu=>(hw u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (fun u hu=>by simp) (by rw [h0,dist_self]) t ht
  have he : gronwallBound 0 (K:ℝ) (0+0) (t-0)=0 := by unfold gronwallBound; split_ifs <;> simp
  rw [he] at hh
  exact dist_le_zero.mp hh

end
end ViramelisIV
#print axioms ViramelisIV.joint_physical_finite_match
