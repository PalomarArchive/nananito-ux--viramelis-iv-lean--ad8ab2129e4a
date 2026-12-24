module
public import DynamicsGeometry

@[expose] public section


namespace ViramelisIV
noncomputable section

def potentialA (b r : ℝ) : ℝ := ((r-b)^2-b^2)/b
def potentialB (b r : ℝ) : ℝ := ((1-b)^2-(r-b)^2)/(1-b)
def potentialC (b r : ℝ) : ℝ := -(r-b)^2/(b*(1-b))

theorem potential_partial_fractions (b r m : ℝ) (hb : b≠0) (hb1 : b≠1)
    (hm : m≠0) (hm1 : m≠1) (hmb : m≠b) :
    potentialA b r/m + potentialB b r/(1-m) + potentialC b r/(m-b) =
    ((m-b)^2-(r-b)^2)/(M m*(m-b)) := by
  unfold potentialA potentialB potentialC M
  field_simp [hb,hb1,hm,hm1,sub_ne_zero.mpr hmb,sub_ne_zero.mpr (Ne.symm hb1),sub_ne_zero.mpr (Ne.symm hm1)]
  ring

theorem lower_strip_energy_negative (b H c k m r : ℝ)
    (hm : m < b) (hr : r < b) (hmr : m ≠ r) (hd : 1/2-k*b<0) :
    (nullcline b k m-nullcline b k r)*(activeF b H c m-activeF b H c r) < 0 := by
  rw [nullcline_diff b k m r (ne_of_lt hm) (ne_of_lt hr)]
  have hp : 0 < (m-b)*(r-b) := mul_pos_of_neg_of_neg (sub_neg.mpr hm) (sub_neg.mpr hr)
  have he : activeF b H c m-activeF b H c r = -(m-r)*(m+r-2*b)/2 := by unfold activeF; ring
  rw [he]
  have hs : 0 < (m-r)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hmr)
  have ht : m+r-2*b<0 := by linarith
  have hn : -(1/2-k*b)*(m-r)^2*(m+r-2*b)<0 :=
    mul_neg_of_pos_of_neg (mul_pos (neg_pos.mpr hd) hs) ht
  have hEq : (1/2-k*b)*(m-r)/((m-b)*(r-b))*(-(m-r)*(m+r-2*b)/2) =
      (-(1/2-k*b)*(m-r)^2*(m+r-2*b))/(2*((m-b)*(r-b))) := by
    field_simp [ne_of_gt hp]
  rw [hEq]
  exact div_neg_of_neg_of_pos hn (by positivity)

theorem critical_line_f (b H c k x : ℝ) (hd : 1/2-k*b=0) :
    activeB b k x b=0 ∧ activeF b H c b=H-c := by
  constructor
  · unfold activeB; linarith
  · unfold activeF; ring

theorem potential_slope_factor (b H c η m r : ℝ)
    (hη : η≠0) (hm : M m≠0) (hmb : m≠b) :
    -(activeF b H c m-activeF b H c r)/(η*M m*(m-b)) =
    (m-r)*((m+r-2*b)/(m-b))/(2*η*M m) := by
  unfold activeF
  field_simp [hη,hm,sub_ne_zero.mpr hmb]
  ring

theorem potential_slope_sign (b H c η m r : ℝ)
    (hη : 0<η) (hm : 0<m ∧ m<1)
    (hstrip : (b<m ∧ b<r) ∨ (m<b ∧ r<b)) :
    (- (activeF b H c m-activeF b H c r)/(η*M m*(m-b)) < 0 ↔ m<r) ∧
    (0 < - (activeF b H c m-activeF b H c r)/(η*M m*(m-b)) ↔ r<m) := by
  have hM : 0<M m := by unfold M; exact mul_pos hm.1 (sub_pos.mpr hm.2)
  have hmb : m≠b := by rcases hstrip with h|h <;> linarith [h.1]
  rw [potential_slope_factor b H c η m r hη.ne' hM.ne' hmb]
  have hratio : 0<(m+r-2*b)/(m-b) := by
    rcases hstrip with h|h
    · exact div_pos (by linarith [h.1,h.2]) (by linarith [h.1])
    · exact div_pos_of_neg_of_neg (by linarith [h.1,h.2]) (by linarith [h.1])
  have hd : 0<2*η*M m := by positivity
  simp only [div_lt_iff₀ hd, lt_div_iff₀ hd, zero_mul]
  constructor
  · constructor
    · intro h
      by_contra hn
      push Not at hn
      exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hn) hratio.le)) h
    · intro h
      exact mul_neg_of_neg_of_pos (sub_neg.mpr h) hratio
  · constructor
    · intro h
      by_contra hn
      push Not at hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hratio.le)) h
    · intro h
      exact mul_pos (sub_pos.mpr h) hratio

theorem perfect_upper_quadratic_negative (u k x : ℝ)
    (hu : 1/2<u ∧ u<1) (hk : k<1) (hx : x<1) :
    (x+nullcline (1/2) k u)/2-k < 0 := by
  have h : 2*k-1-nullcline (1/2) k u=(1-k)*(1-u)/(u-1/2) := by
    unfold nullcline
    field_simp [show u-1/2≠0 by linarith [hu.1],show 2*u-1≠0 by linarith [hu.1]]
    ring
  have hp : 0<(1-k)*(1-u)/(u-1/2) :=
    div_pos (mul_pos (by linarith) (by linarith [hu.2])) (by linarith [hu.1])
  rw [← h] at hp
  linarith

theorem perfect_low_k_field_positive (x m k : ℝ)
    (hx : 0≤x ∧ x<1) (hm : 0<m ∧ m<1) (hk : k≤1/2) :
    0<activeB (1/2) k x m := by
  have h : activeB (1/2) k x m =
      (1-x)*(1-m)/2+x*m/2+(1/2-k)*m := by unfold activeB; ring
  rw [h]
  have h1 := mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hm.2)
  have h2 := mul_nonneg hx.1 hm.1.le
  have h3 := mul_nonneg (sub_nonneg.mpr hk) hm.1.le
  linarith

theorem sliding_tangent_velocity (a b k x : ℝ)
    (hab : 2*b=1+a) (ha : 0<a ∧ a<1)
    (hk1 : 1/2<k) (hk2 : k<1/(2*a))
    (hx : (1/2-k*a)/(b-a)<x) :
    ∃ θ : ℝ, 0<θ ∧ θ<1 ∧
      (1-θ)*inactiveB k a+θ*activeB b k x a=0 := by
  have hi := switching_wall a b k x ha.1 hab ha.2 hk1 hk2
  have hp := hi.1
  have hn := hi.2.mpr hx
  let θ := inactiveB k a/(inactiveB k a-activeB b k x a)
  have hd : 0 < inactiveB k a - activeB b k x a := by linarith
  refine ⟨θ,div_pos hp hd,(div_lt_iff₀ hd).mpr (by linarith),?_⟩
  dsimp [θ]
  field_simp [hd.ne']
  ring

def shootingH (b m : ℝ) : ℝ := m/(b-m)
def shootingF (b k m : ℝ) : ℝ := 1/(2*b)+(1/(2*b)-k)*shootingH b m

theorem shooting_nullcline (b k m : ℝ) (hb : b≠0) (hm : m≠b) :
    shootingF b k m = nullcline b k m := by
  unfold shootingF shootingH nullcline
  field_simp [hb,sub_ne_zero.mpr hm,sub_ne_zero.mpr (Ne.symm hm)]
  ring

theorem shooting_exit_threshold (a b k : ℝ) (hab : 2*b=1+a)
    (hk : k<1) : activeB b k 1 (a/(2*(1-k)))=0 := by
  unfold activeB
  field_simp [show 1-k≠0 by linarith]
  nlinarith

end
end ViramelisIV
#print axioms ViramelisIV.potential_partial_fractions
#print axioms ViramelisIV.lower_strip_energy_negative
#print axioms ViramelisIV.critical_line_f
#print axioms ViramelisIV.potential_slope_factor
#print axioms ViramelisIV.potential_slope_sign
#print axioms ViramelisIV.perfect_upper_quadratic_negative
#print axioms ViramelisIV.perfect_low_k_field_positive
#print axioms ViramelisIV.sliding_tangent_velocity
#print axioms ViramelisIV.shooting_nullcline
#print axioms ViramelisIV.shooting_exit_threshold
