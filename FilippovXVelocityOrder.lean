module
public import FilippovVelocityOrder

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem positive_part_diff (u v : ℝ) : |max 0 u-max 0 v|≤|u-v| := by
  have h1 : max 0 u≤max 0 v+|u-v| := max_le
    (add_nonneg (le_max_left _ _) (abs_nonneg _))
    (by linarith [le_max_right (0:ℝ) v,le_abs_self (u-v)])
  have h2 : max 0 v≤max 0 u+|u-v| := max_le
    (add_nonneg (le_max_left _ _) (abs_nonneg _))
    (by linarith [le_max_right (0:ℝ) u,neg_le_abs (u-v)])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem fullF_unit_bounds (a c m n : ℝ)
    (ha : 0≤a) (hm : 0≤m ∧ m≤1) (hn : 0≤n ∧ n≤1) :
    |fullF a c m|≤1+|c| ∧ |fullF a c n-fullF a c m|≤|n-m| := by
  let V:=fun t : ℝ=>max 0 (t-a)
  have hV (z : ℝ) (hz : 0≤z ∧ z≤1) : 0≤V z ∧ V z≤1 := ⟨le_max_left _ _,max_le (by norm_num) (by linarith [hz.2])⟩
  have hG : |(1-m)*V m/2|≤1 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hm.2) (hV m hm).1) (by norm_num) : 0≤(1-m)*V m/2)]
    have hh := mul_le_mul_of_nonneg_left (hV m hm).2 (sub_nonneg.mpr hm.2)
    linarith [hm.1]
  have hD : |V n-V m|≤|n-m| := by
    have hh := positive_part_diff (n-a) (m-a)
    have he : n-a-(m-a)=n-m := by ring
    rw [he] at hh
    exact hh
  have h1 : |(1-n)*(V n-V m)|≤|n-m| := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hn.2)]
    calc
      _≤(1-n)*|n-m| := mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hn.2)
      _≤_ := mul_le_of_le_one_left (abs_nonneg _) (by linarith [hn.1])
  have h2 : |(m-n)*V m|≤|n-m| := by
    rw [abs_mul,abs_sub_comm m n,abs_of_nonneg (hV m hm).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hV m hm).2
  constructor
  · change |(1-m)*V m/2-c|≤1+|c|
    linarith [abs_sub ((1-m)*V m/2) c]
  · change |(1-n)*V n/2-c-((1-m)*V m/2-c)|≤|n-m|
    have he : (1-n)*V n/2-c-((1-m)*V m/2-c)=((1-n)*(V n-V m)+(m-n)*V m)/2 := by ring
    rw [he,abs_div,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
    linarith [abs_add_le ((1-n)*(V n-V m)) ((m-n)*V m)]

theorem full_x_velocity_onesided (a c x y m n : ℝ)
    (ha : 0≤a) (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1)
    (hm : 0≤m ∧ m≤1) (hn : 0≤n ∧ n≤1) :
    (y-x)*(X y*fullF a c n-X x*fullF a c m)≤(2+|c|)*((y-x)^2+(n-m)^2) := by
  have hX := unit_X_bound_diff y x hy hx
  obtain ⟨hf,hfd⟩:=fullF_unit_bounds a c m n ha hm hn
  have he : X y*fullF a c n-X x*fullF a c m=
      X y*(fullF a c n-fullF a c m)+(X y-X x)*fullF a c m := by ring
  have h1 : |X y*(fullF a c n-fullF a c m)|≤|n-m| := by
    rw [abs_mul,abs_of_nonneg hX.1]
    calc
      _≤X y*|n-m| := mul_le_mul_of_nonneg_left hfd hX.1
      _≤_ := mul_le_of_le_one_left (abs_nonneg _) hX.2.1
  have h2 : |(X y-X x)*fullF a c m|≤|y-x| * (1+|c|) := by
    rw [abs_mul]
    exact mul_le_mul hX.2.2 hf (abs_nonneg _) (abs_nonneg _)
  have h3 : |X y*fullF a c n-X x*fullF a c m|≤|n-m| + |y-x| * (1+|c|) := by
    rw [he]
    linarith [abs_add_le (X y*(fullF a c n-fullF a c m)) ((X y-X x)*fullF a c m)]
  have h4 : (y-x)*(X y*fullF a c n-X x*fullF a c m)≤|y-x| * (|n-m| + |y-x| * (1+|c|)) := by
    calc
      _≤|(y-x)*(X y*fullF a c n-X x*fullF a c m)| := le_abs_self _
      _≤_ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have h5 := sq_nonneg (|y-x|-|n-m|)
  have h6 := mul_nonneg (abs_nonneg c) (sq_nonneg (n-m))
  have h7 : |y-x| * (|n-m| + |y-x| * (1+|c|))=|y-x| * |n-m| + (y-x)^2*(1+|c|) := by
    rw [mul_add,←mul_assoc,←pow_two,sq_abs]
  rw [h7] at h4
  nlinarith [sq_abs (y-x),sq_abs (n-m),sq_nonneg (y-x),sq_nonneg (n-m)]

end
end ViramelisIV
#print axioms ViramelisIV.positive_part_diff
#print axioms ViramelisIV.fullF_unit_bounds
#print axioms ViramelisIV.full_x_velocity_onesided
