module
public import DynamicsCalculus

@[expose] public section

namespace ViramelisIV
noncomputable section

def rootL (q c : ℝ) : ℝ := center q-Real.sqrt (2*(height q-c))
def rootU (q c : ℝ) : ℝ := center q+Real.sqrt (2*(height q-c))

theorem roots_order (q c : ℝ) (hq : 1/2 < q) (_hq1 : q ≤ 1) (hc : 0 < c) (hH : c < height q) :
    leftThreshold q < rootL q c ∧ rootL q c < center q ∧
      center q < rootU q c ∧ rootU q c < 1 := by
  have hp : 0 < 2*(height q-c) := by linarith
  have hs : 0 < Real.sqrt (2*(height q-c)) := Real.sqrt_pos.2 hp
  have hs2 := Real.sq_sqrt hp.le
  have hs' : Real.sqrt (2*(height q-c)) < q-1/2 := by
    by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt (2*(height q-c))+(q-1/2) by linarith)
    have hsq' : Real.sqrt (2*(height q-c)) ^ 2 = (q-1/2)^2-2*c := by
      rw [hs2]
      unfold height
      ring
    nlinarith
  unfold rootL rootU center leftThreshold
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem root_sum (q c : ℝ) : rootL q c+rootU q c=2*center q := by
  unfold rootL rootU
  ring

theorem root_zero (q c : ℝ) (hc : c ≤ height q) :
    activeF (center q) (height q) c (rootL q c)=0 ∧
      activeF (center q) (height q) c (rootU q c)=0 := by
  have hp : 0 ≤ 2*(height q-c) := by linarith
  have hs := Real.sq_sqrt hp
  unfold rootL rootU activeF
  constructor <;> nlinarith

theorem exact_threshold_chain (q c : ℝ) (hq : 1/2 < q) (hq1 : q < 1) (hc : 0 < c) (hH : c < height q) :
    (1/2:ℝ) < 1/(2*rootU q c) ∧
    1/(2*rootU q c) < 1-leftThreshold q/(2*rootL q c) ∧
    1-leftThreshold q/(2*rootL q c) < 1/(2*center q) ∧
    1/(2*center q) < 1-leftThreshold q/(2*rootU q c) ∧
    1-leftThreshold q/(2*rootU q c) < 1/(2*rootL q c) ∧
    1/(2*rootL q c) < 1/(2*leftThreshold q) := by
  obtain ⟨h1,h2,h3,h4⟩ := roots_order q c hq hq1.le hc hH
  exact threshold_chain (leftThreshold q) (rootL q c) (center q) (rootU q c)
    (by unfold leftThreshold; linarith) h1 h2 h3 h4 (by unfold leftThreshold center; ring) (root_sum q c)

theorem lower_trace_negative (b H c k η r : ℝ)
    (hr : r < b) (hf : activeF b H c r=0) (hη : 0 < η) (hri : 0 < r ∧ r < 1)
    (hd : 1/2-k*b < 0) :
    jacTrace b H c k η (nullcline b k r) r < 0 := by
  rw [(equilibrium_jac_det_trace b H c k η r (ne_of_lt hr) hf).2]
  apply div_neg_of_pos_of_neg _ (sub_neg.mpr hr)
  unfold M
  have hM := mul_pos hri.1 (sub_pos.mpr hri.2)
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hη) hM) hd

theorem upper_trace_positive (b H c k η r : ℝ)
    (hr : b < r) (hf : activeF b H c r=0) (hη : 0 < η) (hri : 0 < r ∧ r < 1)
    (hd : 1/2-k*b < 0) :
    0 < jacTrace b H c k η (nullcline b k r) r := by
  rw [(equilibrium_jac_det_trace b H c k η r (ne_of_gt hr) hf).2]
  unfold M
  have hM := mul_pos hri.1 (sub_pos.mpr hri.2)
  exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hη) hM) hd) (sub_pos.mpr hr)

theorem lower_trace_positive (b H c k η r : ℝ)
    (hr : r < b) (hf : activeF b H c r=0) (hη : 0 < η) (hri : 0 < r ∧ r < 1)
    (hd : 0 < 1/2-k*b) :
    0 < jacTrace b H c k η (nullcline b k r) r := by
  rw [(equilibrium_jac_det_trace b H c k η r (ne_of_lt hr) hf).2]
  unfold M
  have hM := mul_pos hri.1 (sub_pos.mpr hri.2)
  exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hη) hM) hd) (sub_neg.mpr hr)

theorem critical_trace_zero (b H c k η r : ℝ) (hr : r ≠ b)
    (hf : activeF b H c r=0) (hd : 1/2-k*b = 0) :
    jacTrace b H c k η (nullcline b k r) r = 0 := by
  rw [(equilibrium_jac_det_trace b H c k η r hr hf).2, hd, mul_zero, zero_div]

theorem active_lyapunov_algebra (b H c k x m p r : ℝ) (hm : m ≠ b) :
    (x-p)*activeF b H c m -
      (activeF b H c m-activeF b H c r)*activeB b k x m/(m-b) =
    (x-p)*activeF b H c r+
      (nullcline b k m-p)*(activeF b H c m-activeF b H c r) := by
  rw [activeB_factor b k x m hm]
  field_simp [sub_ne_zero.mpr hm]
  ring

theorem nullcline_critical (b k m : ℝ) (hm : m ≠ b) (hd : 1/2-k*b=0) :
    nullcline b k m=k := by
  rw [nullcline_decomp b k m hm, hd, zero_div, sub_zero]

theorem critical_energy_algebra (b H c k x m r : ℝ) (hm : m ≠ b)
    (hd : 1/2-k*b=0) (hf : activeF b H c r=0) :
    (x-k)*activeF b H c m-
      (activeF b H c m-activeF b H c r)*activeB b k x m/(m-b)=0 := by
  rw [active_lyapunov_algebra b H c k x m k r hm, nullcline_critical b k m hm hd, hf]
  ring

theorem upper_strip_energy_negative (b H c k m r : ℝ)
    (hm : b < m) (hr : b < r) (hmr : m ≠ r) (hd : 0 < 1/2-k*b) :
    (nullcline b k m-nullcline b k r)*(activeF b H c m-activeF b H c r) < 0 := by
  rw [nullcline_diff b k m r (ne_of_gt hm) (ne_of_gt hr)]
  have hp : 0 < (m-b)*(r-b) := mul_pos (sub_pos.mpr hm) (sub_pos.mpr hr)
  have he : activeF b H c m-activeF b H c r = -(m-r)*(m+r-2*b)/2 := by unfold activeF; ring
  rw [he]
  have hs : 0 < (m-r)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hmr)
  have ht : 0 < m+r-2*b := by linarith
  have hn : -(1/2-k*b)*(m-r)^2*(m+r-2*b)<0 := by
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hs) ht
  have hEq : (1/2-k*b)*(m-r)/((m-b)*(r-b))*(-(m-r)*(m+r-2*b)/2) =
    (-(1/2-k*b)*(m-r)^2*(m+r-2*b))/(2*((m-b)*(r-b))) := by
      field_simp [ne_of_gt hp]
  rw [hEq]
  exact div_neg_of_neg_of_pos hn (by positivity)

end
end ViramelisIV

#print axioms ViramelisIV.roots_order
#print axioms ViramelisIV.root_sum
#print axioms ViramelisIV.root_zero
#print axioms ViramelisIV.exact_threshold_chain
#print axioms ViramelisIV.lower_trace_negative
#print axioms ViramelisIV.upper_trace_positive
#print axioms ViramelisIV.lower_trace_positive
#print axioms ViramelisIV.critical_trace_zero
#print axioms ViramelisIV.active_lyapunov_algebra
#print axioms ViramelisIV.nullcline_critical
#print axioms ViramelisIV.critical_energy_algebra
#print axioms ViramelisIV.upper_strip_energy_negative
