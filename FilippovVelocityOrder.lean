module
public import FilippovNormalOrder

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem unit_X_bound_diff (x y : ℝ) (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1) :
    0≤X x ∧ X x≤1 ∧ |X x-X y|≤|x-y| := by
  have h : X x-X y=(x-y)*(1-x-y) := by unfold X; ring
  have h1 : |1-x-y|≤1 := abs_le.mpr ⟨by linarith [hx.2,hy.2],by linarith [hx.1,hy.1]⟩
  refine ⟨mul_nonneg hx.1 (sub_nonneg.mpr hx.2),?_,?_⟩
  · unfold X; nlinarith
  · rw [h,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1

theorem normal_unit_abs_bound (a b k x m B : ℝ)
    (hb : 0<b ∧ b<1) (hx : 0≤x ∧ x≤1) (hm : 0≤m ∧ m≤1)
    (hB : fullFilippovNormal a b k x m B) : |B|≤2+|k| := by
  have hkm : |k*m|≤|k| := by rw [abs_mul,abs_of_nonneg hm.1]; exact mul_le_of_le_one_right (abs_nonneg _) hm.2
  have hmb : |m-b|≤1 := abs_le.mpr ⟨by linarith [hm.1,hb.2],by linarith [hm.2,hb.1]⟩
  have hxm : |x*(m-b)|≤1 := by rw [abs_mul,abs_of_nonneg hx.1]; nlinarith [mul_le_mul hx.2 hmb (abs_nonneg _) (show (0:ℝ)≤1 by norm_num)]
  have hi : |inactiveB k m|≤2+|k| := by
    unfold inactiveB
    have hh := abs_sub (1/2:ℝ) (k*m)
    norm_num only [abs_of_nonneg (show 0≤(1/2:ℝ) by norm_num)] at hh
    linarith
  have ha : |activeB b k x m|≤2+|k| := by
    unfold activeB
    have hh := abs_sub (1/2:ℝ) (k*m)
    norm_num only [abs_of_nonneg (show 0≤(1/2:ℝ) by norm_num)] at hh
    linarith [abs_add_le (1/2-k*m) (x*(m-b))]
  rcases lt_trichotomy m a with h|h|h
  · rw [hB.1 h]; exact hi
  · exact abs_le.mpr ⟨le_trans (abs_le.mp ha).1 (hB.2.2 h).1,le_trans (hB.2.2 h).2 (abs_le.mp hi).2⟩
  · rw [hB.2.1 h]; exact ha

theorem normal_velocity_order_bound (a b k x y m n B C : ℝ)
    (hab : a<b) (hb : 0<b ∧ b<1) (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1)
    (hm : 0≤m ∧ m≤1) (hn : 0≤n ∧ n≤1) (hmn : m<n)
    (hB : fullFilippovNormal a b k x m B) (hC : fullFilippovNormal a b k y n C) :
    M n*C-M m*B≤(3+2*|k|)*(n-m)+|y-x| := by
  have hnormal := full_normal_order_bound a b k x y m n B C hab hb hx hy hm hn hmn hB hC
  have hBabs := normal_unit_abs_bound a b k x m B hb hx hm hB
  have hM : 0≤M n ∧ M n≤1 ∧ |M n-M m|≤n-m := by
    have h := unit_X_bound_diff n m hn hm
    rw [abs_of_nonneg (sub_nonneg.mpr hmn.le)] at h
    exact h
  let D:=(1+|k|)*(n-m)+|y-x|
  have hD : 0≤D := add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hmn.le)) (abs_nonneg _)
  have h1 : M n*(C-B)≤D := le_trans (mul_le_mul_of_nonneg_left hnormal hM.1) (mul_le_of_le_one_left hD hM.2.1)
  have h2 : (M n-M m)*B≤(n-m)*(2+|k|) := by
    calc
      _≤|(M n-M m)*B| := le_abs_self _
      _≤_ := by rw [abs_mul]; exact mul_le_mul hM.2.2 hBabs (abs_nonneg _) (sub_nonneg.mpr hmn.le)
  unfold D at h1
  nlinarith

theorem normal_velocity_onesided (a b k x y m n B C : ℝ)
    (hab : a<b) (hb : 0<b ∧ b<1) (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1)
    (hm : 0≤m ∧ m≤1) (hn : 0≤n ∧ n≤1)
    (hB : fullFilippovNormal a b k x m B) (hC : fullFilippovNormal a b k y n C) :
    (n-m)*(M n*C-M m*B)≤(4+2*|k|)*((n-m)^2+(y-x)^2) := by
  rcases lt_trichotomy m n with hl|he|hg
  · have hh := normal_velocity_order_bound a b k x y m n B C hab hb hx hy hm hn hl hB hC
    have h := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hl.le)
    have h1 := sq_nonneg ((n-m)-|y-x|)
    have hk := mul_nonneg (abs_nonneg k) (sq_nonneg (y-x))
    nlinarith [sq_abs (y-x),sq_nonneg (n-m),sq_nonneg (y-x)]
  · subst n
    simp
    positivity
  · have hh := normal_velocity_order_bound a b k y x n m C B hab hb hy hx hn hm hg hC hB
    have h := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hg.le)
    have h1 := sq_nonneg ((m-n)-|x-y|)
    have hk := mul_nonneg (abs_nonneg k) (sq_nonneg (x-y))
    nlinarith [sq_abs (x-y),sq_nonneg (m-n),sq_nonneg (x-y)]

end
end ViramelisIV
#print axioms ViramelisIV.unit_X_bound_diff
#print axioms ViramelisIV.normal_unit_abs_bound
#print axioms ViramelisIV.normal_velocity_order_bound
#print axioms ViramelisIV.normal_velocity_onesided
