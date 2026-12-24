module
public import DecisionFinite
public import Mathlib.Tactic.LinearCombination

@[expose] public section


namespace ViramelisIV
noncomputable section

def X (x : ℝ) : ℝ := x*(1-x)
def M (m : ℝ) : ℝ := m*(1-m)
def activeF (b H c m : ℝ) : ℝ := H-(m-b)^2/2-c
def activeB (b k x m : ℝ) : ℝ := 1/2-k*m+x*(m-b)
def inactiveB (k m : ℝ) : ℝ := 1/2-k*m
def nullcline (b k m : ℝ) : ℝ := (k*m-1/2)/(m-b)

theorem activeB_factor (b k x m : ℝ) (hm : m ≠ b) :
    activeB b k x m = (m-b)*(x-nullcline b k m) := by
  unfold activeB nullcline
  field_simp [sub_ne_zero.mpr hm]
  ring

theorem nullcline_decomp (b k m : ℝ) (hm : m ≠ b) :
    nullcline b k m = k-(1/2-k*b)/(m-b) := by
  unfold nullcline
  field_simp [sub_ne_zero.mpr hm]
  ring

theorem nullcline_diff (b k m r : ℝ) (hm : m ≠ b) (hr : r ≠ b) :
    nullcline b k m-nullcline b k r =
      (1/2-k*b)*(m-r)/((m-b)*(r-b)) := by
  unfold nullcline
  field_simp [sub_ne_zero.mpr hm, sub_ne_zero.mpr hr]
  ring

theorem active_equilibrium (b H c k x m η : ℝ)
    (hx : 0 < x ∧ x < 1) (hm : 0 < m ∧ m < 1) (ηp : 0 < η) (hmb : m ≠ b) :
    (X x*activeF b H c m=0 ∧ η*M m*activeB b k x m=0) ↔
      (activeF b H c m=0 ∧ x=nullcline b k m) := by
  have hx0 : X x ≠ 0 := by unfold X; exact ne_of_gt (mul_pos hx.1 (sub_pos.mpr hx.2))
  have hm0 : η*M m ≠ 0 := by unfold M; exact ne_of_gt (mul_pos ηp (mul_pos hm.1 (sub_pos.mpr hm.2)))
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hx0, or_iff_right hm0,
    activeB_factor b k x m hmb, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hmb), sub_eq_zero]

theorem threshold_chain (a l b u : ℝ)
    (ha : 0 < a) (hal : a < l) (hlb : l < b) (hbu : b < u) (hu : u < 1)
    (hab : 2*b=1+a) (hlu : l+u=2*b) :
    (1/2:ℝ) < 1/(2*u) ∧
    1/(2*u) < 1-a/(2*l) ∧
    1-a/(2*l) < 1/(2*b) ∧
    1/(2*b) < 1-a/(2*u) ∧
    1-a/(2*u) < 1/(2*l) ∧
    1/(2*l) < 1/(2*a) := by
  have lp : 0 < l := by linarith
  have bp : 0 < b := by linarith
  have up : 0 < u := by linarith
  have ap : 0 < 2*a := by positivity
  have lp2 : 0 < 2*l := by positivity
  have bp2 : 0 < 2*b := by positivity
  have up2 : 0 < 2*u := by positivity
  have decomp (z : ℝ) (hz : 0 < 2*z) : 1-a/(2*z)=(2*z-a)/(2*z) := by
    calc
      1-a/(2*z) = (2*z)/(2*z)-a/(2*z) := by rw [div_self (ne_of_gt hz)]
      _ = _ := (sub_div _ _ _).symm
  have aux1 : (1:ℝ)/2 < 1/(2*u) := (lt_div_iff₀ up2).mpr (by nlinarith)
  have aux2 : 1/(2*u) < 1-a/(2*l) := by
    rw [decomp l lp2]
    apply (div_lt_div_iff₀ up2 lp2).mpr
    rw [show a=l+u-1 by linarith]
    nlinarith [mul_pos (show 0 < u-l by linarith) (show 0 < 1-u by linarith)]
  have aux3 : 1-a/(2*l) < 1/(2*b) := by
    rw [decomp l lp2]
    apply (div_lt_div_iff₀ lp2 bp2).mpr
    rw [show a=2*b-1 by linarith]
    nlinarith [mul_pos (show 0 < 2*b-1 by linarith) (show 0 < b-l by linarith)]
  have aux4 : 1/(2*b) < 1-a/(2*u) := by
    rw [decomp u up2]
    apply (div_lt_div_iff₀ bp2 up2).mpr
    rw [show a=2*b-1 by linarith]
    nlinarith [mul_pos (show 0 < 2*b-1 by linarith) (show 0 < u-b by linarith)]
  have aux5 : 1-a/(2*u) < 1/(2*l) := by
    rw [decomp u up2]
    apply (div_lt_div_iff₀ up2 lp2).mpr
    rw [show a=l+u-1 by linarith]
    nlinarith [mul_pos (show 0 < u-l by linarith) (show 0 < 1-l by linarith)]
  have aux6 : 1/(2*l) < 1/(2*a) := (div_lt_div_iff₀ lp2 ap).mpr (by linarith)
  exact ⟨aux1,aux2,aux3,aux4,aux5,aux6⟩

theorem upper_equilibrium_range (a b u k : ℝ)
    (_ha : 0 < a) (hbu : b < u) (hu : 0 < u) (hab : 2*b=1+a) :
    (0 < nullcline b k u ∧ nullcline b k u < 1) ↔
       1/(2*u) < k ∧ k < 1-a/(2*u) := by
  have hd : 0 < u-b := by linarith
  have h2u : 0 < 2*u := by positivity
  unfold nullcline
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd, div_lt_iff₀ h2u]
  have haux : k < 1-a/(2*u) ↔ k*(2*u)<2*u-a := by
    have he : 1-a/(2*u)=(2*u-a)/(2*u) := by
      calc
        1-a/(2*u) = (2*u)/(2*u)-a/(2*u) := by rw [div_self (ne_of_gt h2u)]
        _ = _ := (sub_div _ _ _).symm
    rw [he, lt_div_iff₀ h2u]
  rw [haux]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1,h.2]

theorem lower_equilibrium_range (a b l k : ℝ)
    (_ha : 0 < a) (hlb : l < b) (hl : 0 < l) (hab : 2*b=1+a) :
    (0 < nullcline b k l ∧ nullcline b k l < 1) ↔
       1-a/(2*l) < k ∧ k < 1/(2*l) := by
  have hd : l-b < 0 := by linarith
  have h2l : 0 < 2*l := by positivity
  unfold nullcline
  rw [lt_div_iff_of_neg hd, div_lt_iff_of_neg hd, lt_div_iff₀ h2l]
  have haux : 1-a/(2*l) < k ↔ 2*l-a < k*(2*l) := by
    have he : 1-a/(2*l)=(2*l-a)/(2*l) := by
      calc
        1-a/(2*l) = (2*l)/(2*l)-a/(2*l) := by rw [div_self (ne_of_gt h2l)]
        _ = _ := (sub_div _ _ _).symm
    rw [he, div_lt_iff₀ h2l]
  rw [haux]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1,h.2]

theorem active_center_direction (b k x : ℝ) (hb : 0 < b) :
    (0 < activeB b k x b ↔ k < 1/(2*b)) ∧
    (activeB b k x b < 0 ↔ 1/(2*b) < k) := by
  have hp : 0 < 2*b := by positivity
  unfold activeB
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> constructor <;> intro h <;> nlinarith

theorem switching_wall (a b k x : ℝ) (ha : 0 < a) (hab : 2*b=1+a) (ha1 : a < 1)
    (_hk1 : 1/2 < k) (hk2 : k < 1/(2*a)) :
    0 < inactiveB k a ∧
    (activeB b k x a < 0 ↔ (1/2-k*a)/(b-a) < x) := by
  have hp : 0 < 2*a := by positivity
  have hd : 0 < b-a := by linarith
  have hk2' := (lt_div_iff₀ hp).mp hk2
  unfold inactiveB activeB
  rw [div_lt_iff₀ hd]
  exact ⟨by nlinarith, by constructor <;> intro h <;> nlinarith⟩

theorem perfect_lyapunov_identity (x p m r k c : ℝ)
    (hr : activeB (1/2) k p r = 0) :
    (x-p)*(m*(1-m)/2-c)+(m-r)*activeB (1/2) k x m =
      (x-p)*(r*(1-r)/2-c)+((x+p)/2-k)*(m-r)^2 := by
  unfold activeB at *
  linear_combination (m-r)*hr

theorem symmetric_coordination_sum (x y γ : ℝ) :
    X x*(γ*y-γ/2)+X y*(γ*x-γ/2) =
      γ*(x+y-1)*(x+y-2*x*y)/2 := by
  unfold X
  ring

theorem coordination_direction (x y γ : ℝ) (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) (hg : 0 < γ) :
    (0 < X x*(γ*y-γ/2)+X y*(γ*x-γ/2) ↔ 1 < x+y) := by
  rw [symmetric_coordination_sum]
  have hp : 0 < x+y-2*x*y := by
    have h1 := mul_pos hx.1 (show 0 < 1-y by linarith)
    have h2 := mul_pos hy.1 (show 0 < 1-x by linarith)
    nlinarith
  rw [div_pos_iff]
  constructor
  · intro h
    rcases h with h | h
    · have h' := (mul_pos_iff.mp h.1)
      rcases h' with h' | h'
      · rcases mul_pos_iff.mp h'.1 with hh | hh
        · linarith
        · linarith
      · linarith
    · norm_num at h
  · intro h
    left
    exact ⟨mul_pos (mul_pos hg (by linarith)) hp, by norm_num⟩

end
end ViramelisIV

#print axioms ViramelisIV.activeB_factor
#print axioms ViramelisIV.nullcline_decomp
#print axioms ViramelisIV.nullcline_diff
#print axioms ViramelisIV.active_equilibrium
#print axioms ViramelisIV.threshold_chain
#print axioms ViramelisIV.upper_equilibrium_range
#print axioms ViramelisIV.lower_equilibrium_range
#print axioms ViramelisIV.active_center_direction
#print axioms ViramelisIV.switching_wall
#print axioms ViramelisIV.perfect_lyapunov_identity
#print axioms ViramelisIV.symmetric_coordination_sum
#print axioms ViramelisIV.coordination_direction
