module
public import DynamicsAlgebra

@[expose] public section


open Set
namespace ViramelisIV
noncomputable section

theorem strip_energy_exact_sign_identity (b H c k m r : ℝ)
    (hm : m≠b) (hr : r≠b) :
    (nullcline b k m-nullcline b k r)*(activeF b H c m-activeF b H c r) =
      -(1/2-k*b)*(m-r)^2*(m+r-2*b)/(2*(m-b)*(r-b)) := by
  unfold nullcline activeF
  field_simp [sub_ne_zero.mpr hm,sub_ne_zero.mpr hr]
  ring

theorem strip_energy_scaled_nonnegative (b H c k m r : ℝ)
    (hstrip : (b<m ∧ b<r) ∨ (m<b ∧ r<b)) :
    0≤ (-(1/2-k*b)*(r-b)) *
      ((nullcline b k m-nullcline b k r)*(activeF b H c m-activeF b H c r)) := by
  have hm : m≠b := by rcases hstrip with h|h <;> linarith [h.1]
  have hr : r≠b := by rcases hstrip with h|h <;> linarith [h.2]
  rw [strip_energy_exact_sign_identity b H c k m r hm hr]
  have hden : 0<2*(m-b)*(r-b) := by
    rcases hstrip with h|h
    · exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr h.1)) (sub_pos.mpr h.2)
    · have h1 : m-b<0 := sub_neg.mpr h.1
      have h2 : r-b<0 := sub_neg.mpr h.2
      nlinarith [mul_pos_of_neg_of_neg h1 h2]
  have hprod : 0≤(r-b)*(m+r-2*b) := by
    rcases hstrip with h|h
    · exact mul_nonneg (by linarith [h.2]) (by linarith [h.1,h.2])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h.2]) (by linarith [h.1,h.2])
  rw [←mul_div_assoc]
  apply div_nonneg _ hden.le
  calc
    _=(1/2-k*b)^2*(m-r)^2*((r-b)*(m+r-2*b)) := by ring
    _≥0 := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hprod

theorem strip_energy_scaled_positive (b H c k m r : ℝ)
    (hstrip : (b<m ∧ b<r) ∨ (m<b ∧ r<b))
    (hneq : 1/2-k*b≠0) (hmr : m≠r) :
    0< (-(1/2-k*b)*(r-b)) *
      ((nullcline b k m-nullcline b k r)*(activeF b H c m-activeF b H c r)) := by
  have hm : m≠b := by rcases hstrip with h|h <;> linarith [h.1]
  have hr : r≠b := by rcases hstrip with h|h <;> linarith [h.2]
  rw [strip_energy_exact_sign_identity b H c k m r hm hr]
  have hden : 0<2*(m-b)*(r-b) := by
    rcases hstrip with h|h
    · exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr h.1)) (sub_pos.mpr h.2)
    · have h1 : m-b<0 := sub_neg.mpr h.1
      have h2 : r-b<0 := sub_neg.mpr h.2
      nlinarith [mul_pos_of_neg_of_neg h1 h2]
  have hprod : 0<(r-b)*(m+r-2*b) := by
    rcases hstrip with h|h
    · exact mul_pos (by linarith [h.2]) (by linarith [h.1,h.2])
    · exact mul_pos_of_neg_of_neg (by linarith [h.2]) (by linarith [h.1,h.2])
  rw [←mul_div_assoc]
  apply div_pos _ hden
  calc
    _=(1/2-k*b)^2*(m-r)^2*((r-b)*(m+r-2*b)) := by ring
    _>0 := mul_pos (mul_pos (sq_pos_of_ne_zero hneq) (sq_pos_of_ne_zero (sub_ne_zero.mpr hmr))) hprod

end
end ViramelisIV
#print axioms ViramelisIV.strip_energy_exact_sign_identity
#print axioms ViramelisIV.strip_energy_scaled_nonnegative
#print axioms ViramelisIV.strip_energy_scaled_positive
