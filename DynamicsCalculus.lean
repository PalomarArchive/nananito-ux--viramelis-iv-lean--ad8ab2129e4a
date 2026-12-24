module
public import DynamicsAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section


namespace ViramelisIV
noncomputable section

def xField (b H c x m : ℝ) : ℝ := X x*activeF b H c m
def mField (b k η x m : ℝ) : ℝ := η*M m*activeB b k x m

theorem hasDerivAt_X (x : ℝ) : HasDerivAt X (1-2*x) x := by
  have h := HasDerivAt.mul (hasDerivAt_id x) (HasDerivAt.const_sub 1 (hasDerivAt_id x))
  convert h using 1
  · funext z; rfl
  · simp only [id_eq]; ring

theorem hasDerivAt_M (m : ℝ) : HasDerivAt M (1-2*m) m := by
  exact hasDerivAt_X m

theorem hasDerivAt_activeF (b H c m : ℝ) :
    HasDerivAt (fun m => activeF b H c m) (b-m) m := by
  have h0 := HasDerivAt.sub_const b (hasDerivAt_id m)
  have h1 := HasDerivAt.pow h0 2
  have h2 := HasDerivAt.div_const h1 2
  have h := HasDerivAt.const_sub H h2
  have h' := HasDerivAt.sub_const c h
  convert h' using 1
  · funext z; rfl
  · simp only [id_eq]; ring

theorem hasDerivAt_activeB_x (b k m x : ℝ) :
    HasDerivAt (fun x => activeB b k x m) (m-b) x := by
  have h := HasDerivAt.add (hasDerivAt_const x (1/2-k*m : ℝ)) (HasDerivAt.mul_const (hasDerivAt_id x) (m-b))
  convert h using 1
  · funext z; rfl
  · ring

theorem hasDerivAt_activeB_m (b k x m : ℝ) :
    HasDerivAt (fun m => activeB b k x m) (x-k) m := by
  have h1 := HasDerivAt.const_mul k (hasDerivAt_id m)
  have h2 := HasDerivAt.const_sub (1/2 : ℝ) h1
  have h3 := HasDerivAt.const_mul x (HasDerivAt.sub_const b (hasDerivAt_id m))
  have h := HasDerivAt.add h2 h3
  convert h using 1
  · funext z; rfl
  · ring

theorem hasDerivAt_xField_x (b H c x m : ℝ) :
    HasDerivAt (fun x => xField b H c x m) ((1-2*x)*activeF b H c m) x := by
  exact HasDerivAt.mul_const (hasDerivAt_X x) (activeF b H c m)

theorem hasDerivAt_xField_m (b H c x m : ℝ) :
    HasDerivAt (fun m => xField b H c x m) (X x*(b-m)) m := by
  exact HasDerivAt.const_mul (X x) (hasDerivAt_activeF b H c m)

theorem hasDerivAt_mField_x (b k η x m : ℝ) :
    HasDerivAt (fun x => mField b k η x m) (η*M m*(m-b)) x := by
  exact HasDerivAt.const_mul (η*M m) (hasDerivAt_activeB_x b k m x)

theorem hasDerivAt_mField_m (b k η x m : ℝ) :
    HasDerivAt (fun m => mField b k η x m)
      (η*(1-2*m)*activeB b k x m+η*M m*(x-k)) m := by
  have h := HasDerivAt.mul (HasDerivAt.const_mul η (hasDerivAt_M m)) (hasDerivAt_activeB_m b k x m)
  convert h using 1
  · funext z; rfl
  

def jacDet (b H c k η x m : ℝ) : ℝ :=
  deriv (fun x => xField b H c x m) x * deriv (fun m => mField b k η x m) m -
  deriv (fun m => xField b H c x m) m * deriv (fun x => mField b k η x m) x

def jacTrace (b H c k η x m : ℝ) : ℝ :=
  deriv (fun x => xField b H c x m) x + deriv (fun m => mField b k η x m) m

theorem equilibrium_jac_det_trace (b H c k η r : ℝ)
    (hr : r ≠ b) (hf : activeF b H c r=0) :
    jacDet b H c k η (nullcline b k r) r = η*M r*X (nullcline b k r)*(r-b)^2 ∧
    jacTrace b H c k η (nullcline b k r) r = -η*M r*(1/2-k*b)/(r-b) := by
  have hb : activeB b k (nullcline b k r) r = 0 := by
    rw [activeB_factor b k (nullcline b k r) r hr, sub_self, mul_zero]
  unfold jacDet jacTrace
  rw [(hasDerivAt_xField_x b H c (nullcline b k r) r).deriv,
      (hasDerivAt_xField_m b H c (nullcline b k r) r).deriv,
      (hasDerivAt_mField_x b k η (nullcline b k r) r).deriv,
      (hasDerivAt_mField_m b k η (nullcline b k r) r).deriv, hf, hb]
  constructor
  · ring
  · rw [nullcline_decomp b k r hr]
    field_simp [sub_ne_zero.mpr hr]
    ring

theorem equilibrium_det_pos (b H c k η r : ℝ)
    (hr : r ≠ b) (hf : activeF b H c r=0) (hη : 0 < η) (hri : 0 < r ∧ r < 1)
    (hx : 0 < nullcline b k r ∧ nullcline b k r < 1) :
    0 < jacDet b H c k η (nullcline b k r) r := by
  rw [(equilibrium_jac_det_trace b H c k η r hr hf).1]
  unfold X M
  have h1 : 0 < r*(1-r) := mul_pos hri.1 (sub_pos.mpr hri.2)
  have h2 : 0 < nullcline b k r*(1-nullcline b k r) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have h3 : 0 < (r-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr)
  exact mul_pos (mul_pos (mul_pos hη h1) h2) h3

theorem upper_trace_negative (b H c k η r : ℝ)
    (hr : b < r) (hf : activeF b H c r=0) (hη : 0 < η) (hri : 0 < r ∧ r < 1)
    (hd : 0 < 1/2-k*b) :
    jacTrace b H c k η (nullcline b k r) r < 0 := by
  rw [(equilibrium_jac_det_trace b H c k η r (ne_of_gt hr) hf).2]
  apply div_neg_of_neg_of_pos _ (sub_pos.mpr hr)
  unfold M
  have hM := mul_pos hri.1 (sub_pos.mpr hri.2)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hη) hM) hd

end
end ViramelisIV

#print axioms ViramelisIV.hasDerivAt_X
#print axioms ViramelisIV.hasDerivAt_M
#print axioms ViramelisIV.hasDerivAt_activeF
#print axioms ViramelisIV.hasDerivAt_activeB_x
#print axioms ViramelisIV.hasDerivAt_activeB_m
#print axioms ViramelisIV.hasDerivAt_xField_x
#print axioms ViramelisIV.hasDerivAt_xField_m
#print axioms ViramelisIV.hasDerivAt_mField_x
#print axioms ViramelisIV.hasDerivAt_mField_m
#print axioms ViramelisIV.equilibrium_jac_det_trace
#print axioms ViramelisIV.equilibrium_det_pos
#print axioms ViramelisIV.upper_trace_negative
