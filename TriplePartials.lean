module
public import UniformParameterRemainder
public import SaddleRegularContinuity

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def partialP (F : ℝ×ℝ×ℝ→ℝ) (p u y : ℝ) : ℝ :=
  (fderiv ℝ F (p,u,y)) (1,0,0)

def partialY (F : ℝ×ℝ×ℝ→ℝ) (p u y : ℝ) : ℝ :=
  (fderiv ℝ F (p,u,y)) (0,0,1)

theorem triple_parameter_derivative (F : ℝ×ℝ×ℝ→ℝ) (p u y : ℝ)
    (hF : ContDiffAt ℝ 1 F (p,u,y)) :
    HasDerivAt (fun z=>F (z,u,y)) (partialP F p u y) p := by
  have hh : HasDerivAt (fun z:ℝ=>(z,u,y)) ((1:ℝ),(0:ℝ),(0:ℝ)) p :=
    (hasDerivAt_id p).prodMk ((hasDerivAt_const p u).prodMk (hasDerivAt_const p y))
  exact (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p hh

theorem triple_height_derivative (F : ℝ×ℝ×ℝ→ℝ) (p u y : ℝ)
    (hF : ContDiffAt ℝ 1 F (p,u,y)) :
    HasDerivAt (fun z=>F (p,u,z)) (partialY F p u y) y := by
  have hh : HasDerivAt (fun z:ℝ=>(p,u,z)) ((0:ℝ),(0:ℝ),(1:ℝ)) y :=
    (hasDerivAt_const y p).prodMk ((hasDerivAt_const y u).prodMk (hasDerivAt_id y))
  exact (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y hh

theorem triple_parameter_partial_continuousAt (F : ℝ×ℝ×ℝ→ℝ) (p u y : ℝ)
    (hF : ContDiffAt ℝ 1 F (p,u,y)) :
    ContinuousAt (fun z:ℝ×ℝ×ℝ=>partialP F z.1 z.2.1 z.2.2) (p,u,y) := by
  have hh := hF.continuousAt_fderiv (by norm_num)
  exact hh.clm_apply continuousAt_const

theorem triple_height_partial_continuousAt (F : ℝ×ℝ×ℝ→ℝ) (p u y : ℝ)
    (hF : ContDiffAt ℝ 1 F (p,u,y)) :
    ContinuousAt (fun z:ℝ×ℝ×ℝ=>partialY F z.1 z.2.1 z.2.2) (p,u,y) := by
  have hh := hF.continuousAt_fderiv (by norm_num)
  exact hh.clm_apply continuousAt_const

end
end ViramelisIV
#print axioms ViramelisIV.triple_parameter_derivative
#print axioms ViramelisIV.triple_height_derivative
#print axioms ViramelisIV.triple_parameter_partial_continuousAt
#print axioms ViramelisIV.triple_height_partial_continuousAt
