module
public import CoordinationGraphEndpoints

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def activeXVel (b H c x m : ℝ) : ℝ := X x*activeF b H c m
def activeMVel (b η k x m : ℝ) : ℝ := η*M m*activeB b k x m
def activeMAccel (b H c η k x m : ℝ) : ℝ :=
  η*((1-2*m)*activeMVel b η k x m*activeB b k x m+
    M m*(-k*activeMVel b η k x m+activeXVel b H c x m*(m-b)+x*activeMVel b η k x m))

theorem activeMVel_bound (b η k : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ x m : ℝ,0≤x → x≤1 → 0≤m → m≤1 → |activeMVel b η k x m|≤C := by
  apply compact_square_bound
  unfold activeMVel M activeB
  fun_prop

theorem activeMAccel_bound (b H c η k : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ x m : ℝ,0≤x → x≤1 → 0≤m → m≤1 → |activeMAccel b H c η k x m|≤C := by
  apply compact_square_bound
  unfold activeMAccel activeMVel activeXVel M X activeB activeF
  fun_prop

theorem activeMVel_derivative (x m : ℝ→ℝ) (t b H c η k : ℝ)
    (hxd : HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    HasDerivAt (fun z=>activeMVel b η k (x z) (m z)) (activeMAccel b H c η k (x t) (m t)) t := by
  have hm := hmd.mul (hmd.const_sub 1)
  have hB := ((hmd.const_mul k).const_sub (1/2)).add (hxd.mul (hmd.sub_const b))
  have hh := (hm.mul hB).const_mul η
  convert hh using 1
  · funext z
    unfold activeMVel M activeB
    simp only [Pi.mul_apply,Pi.add_apply]
    ring
  · unfold activeMAccel M activeB
    simp only [Pi.mul_apply,Pi.add_apply]
    ring

theorem active_strip_dissipation_identity (b H c k m r : ℝ) (hm : m≠b) (hr : r≠b) :
    (nullcline b k m-nullcline b k r)*(activeF b H c m-activeF b H c r) =
      -(1/2-k*b)*(m-r)^2*(1/(m-b)+1/(r-b))/2 := by
  rw [nullcline_diff b k m r hm hr]
  unfold activeF
  field_simp [sub_ne_zero.mpr hm,sub_ne_zero.mpr hr]
  ring

theorem active_upper_uniform_dissipation (b H c k m r : ℝ) (hm : b<m) (hr : b<r)
    (hd : 0<1/2-k*b) :
    (nullcline b k m-nullcline b k r)*(activeF b H c m-activeF b H c r) ≤
      -((1/2-k*b)/(2*(r-b)))*(m-r)^2 := by
  rw [active_strip_dissipation_identity b H c k m r hm.ne' hr.ne']
  have h1 : 0≤1/(m-b) := (div_pos (by norm_num) (sub_pos.mpr hm)).le
  have h2 := mul_nonneg (mul_nonneg hd.le (sq_nonneg (m-r))) h1
  have hne : r-b≠0 := by linarith
  have hid : -((1/2-k*b)/(2*(r-b)))*(m-r)^2=-(1/2-k*b)*(m-r)^2*(1/(r-b))/2 := by
    field_simp [hne]
  rw [hid]
  nlinarith only [h2]

theorem active_lower_uniform_dissipation (b H c k m r : ℝ) (hm : m<b) (hr : r<b)
    (hd : 1/2-k*b<0) :
    (nullcline b k m-nullcline b k r)*(activeF b H c m-activeF b H c r) ≤
      -((1/2-k*b)/(2*(r-b)))*(m-r)^2 := by
  rw [active_strip_dissipation_identity b H c k m r hm.ne hr.ne]
  have h1 : 1/(m-b)≤0 := (div_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hm)).le
  have h2 := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hd.le (sq_nonneg (m-r))) h1
  have hne : r-b≠0 := by linarith
  have hid : -((1/2-k*b)/(2*(r-b)))*(m-r)^2=-(1/2-k*b)*(m-r)^2*(1/(r-b))/2 := by
    field_simp [hne]
  rw [hid]
  nlinarith only [h2]

end
end ViramelisIV
#print axioms ViramelisIV.activeMVel_bound
#print axioms ViramelisIV.activeMAccel_bound
#print axioms ViramelisIV.activeMVel_derivative
#print axioms ViramelisIV.active_strip_dissipation_identity
#print axioms ViramelisIV.active_upper_uniform_dissipation
#print axioms ViramelisIV.active_lower_uniform_dissipation
