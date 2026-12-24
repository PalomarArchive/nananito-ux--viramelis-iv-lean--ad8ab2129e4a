module
public import ShootingVariationalDeterminant

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem shootingF_parameter_derivative (b k m : ℝ) :
    HasDerivAt (fun j=>shootingF b j m) (-shootingH b m) k := by
  have hh := ((hasDerivAt_id k).const_sub (1/(2*b))).mul_const (shootingH b m)
  convert hh.const_add (1/(2*b)) using 1
  · funext j; unfold shootingF; simp only [id_eq]
  · ring

theorem shootingG_cost_derivative (b H c η m : ℝ) :
    HasDerivAt (fun d=>shootingG b H d η m) (-1/(η*M m*(b-m))) c := by
  have hh := (hasDerivAt_id c).const_sub (H-(m-b)^2/2)
  convert hh.div_const (η*M m*(b-m)) using 1
  rfl

theorem shootingG_height_differentiable (b H c η m : ℝ)
    (hb : 0<b ∧ b<1) (hm : 0<m ∧ m<b) (hη : 0<η) :
    DifferentiableAt ℝ (shootingG b H c η) m := by
  have hnum : DifferentiableAt ℝ (activeF b H c) m := by unfold activeF; fun_prop
  have hden : DifferentiableAt ℝ (fun z : ℝ=>η*M z*(b-z)) m := by unfold M; fun_prop
  exact hnum.div hden (by unfold M; exact (mul_pos (mul_pos hη (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb.2)))) (sub_pos.mpr hm.2)).ne')

end
end ViramelisIV
#print axioms ViramelisIV.shootingF_parameter_derivative
#print axioms ViramelisIV.shootingG_cost_derivative
#print axioms ViramelisIV.shootingG_height_differentiable
