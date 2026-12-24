module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JointBoxAncientFamily
public import TripleAncientDerivative

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 2000000

def jointLineField (F : ShootingFullParams×ℝ×ℝ→ℝ) (p h : ShootingFullParams) (z : ℝ×ℝ×ℝ) : ℝ :=
  F (p+z.1 • h,z.2.1,z.2.2)

theorem joint_line_partial_height (F : ShootingFullParams×ℝ×ℝ→ℝ) (p h : ShootingFullParams) (z u y : ℝ)
    (hCD : ContDiffAt ℝ 1 F (p+z • h,u,y)) :
    partialY (jointLineField F p h) z u y=jointPartialY F (p+z • h) u y := by
  have hline : ContDiffAt ℝ 1 (jointLineField F p h) (z,u,y) := by
    have hh : ContDiffAt ℝ 1 (fun w:ℝ×ℝ×ℝ=>(p+w.1 • h,w.2.1,w.2.2)) (z,u,y) := by fun_prop
    exact hCD.comp (z,u,y) hh
  have h1 := triple_height_derivative (jointLineField F p h) z u y hline
  have h2 := joint_height_derivative F (p+z • h) u y hCD
  exact h1.unique h2

theorem joint_line_partial_parameter (F : ShootingFullParams×ℝ×ℝ→ℝ) (p h : ShootingFullParams) (z u y : ℝ)
    (hCD : ContDiffAt ℝ 1 F (p+z • h,u,y)) :
    partialP (jointLineField F p h) z u y=(fderiv ℝ F (p+z • h,u,y)) (h,0,0) := by
  have hline : ContDiffAt ℝ 1 (jointLineField F p h) (z,u,y) := by
    have hh : ContDiffAt ℝ 1 (fun w:ℝ×ℝ×ℝ=>(p+w.1 • h,w.2.1,w.2.2)) (z,u,y) := by fun_prop
    exact hCD.comp (z,u,y) hh
  have h1 := triple_parameter_derivative (jointLineField F p h) z u y hline
  have hv : HasDerivAt (fun w:ℝ=>p+w • h) h z := by
    convert ((hasDerivAt_id z).smul_const h).const_add p using 1 <;> simp [id_eq]
  have hh : HasDerivAt (fun w:ℝ=>(p+w • h,u,y)) (h,0,0) z :=
    hv.prodMk ((hasDerivAt_const z u).prodMk (hasDerivAt_const z y))
  have h2 := (hCD.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z hh
  exact h1.unique h2

end
end ViramelisIV
#print axioms ViramelisIV.joint_line_partial_height
#print axioms ViramelisIV.joint_line_partial_parameter
