module
public import CyclePhaseCapture

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem full_normal_order_bound (a b k x y m n B C : ℝ)
    (hab : a<b) (hb : 0<b ∧ b<1) (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1)
    (hm : 0≤m ∧ m≤1) (hn : 0≤n ∧ n≤1)
    (hmn : m<n)
    (hB : fullFilippovNormal a b k x m B) (hC : fullFilippovNormal a b k y n C) :
    C-B≤(1+|k|)*(n-m)+|y-x| := by
  have hk : -k≤|k| := neg_le_abs k
  have hmb : |n-b|≤1 := abs_le.mpr ⟨by linarith [hn.1,hb.2],by linarith [hn.2,hb.1]⟩
  have hxD : (y-x)*(n-b)≤|y-x| := by
    calc
      _≤|(y-x)*(n-b)| := le_abs_self _
      _≤_ := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hmb
  have hkd := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hmn.le)
  have hxd := mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr hmn.le)
  rcases lt_trichotomy n a with hna|hna|hna
  · rw [hC.1 hna,hB.1 (lt_trans hmn hna)]
    unfold inactiveB
    linarith [abs_nonneg (y-x)]
  · have hma : m<a := hna ▸ hmn
    rw [hB.1 hma]
    have hnC := (hC.2.2 hna).2
    unfold inactiveB at *
    linarith [abs_nonneg (y-x)]
  · rw [hC.2.1 hna]
    rcases lt_trichotomy m a with hma|hma|hma
    · rw [hB.1 hma]
      have hya : y*(n-b)≤n-m := by
        have h1 := mul_nonpos_of_nonneg_of_nonpos hy.1 (show a-b≤0 by linarith)
        have h2 := mul_le_mul_of_nonneg_right hy.2 (sub_nonneg.mpr hna.le)
        nlinarith
      unfold activeB inactiveB
      linarith [abs_nonneg (y-x)]
    · have hB' := (hB.2.2 hma).1
      unfold activeB at *
      have hh : y*(n-b)-x*(m-b)=(y-x)*(n-b)+x*(n-m) := by ring
      linarith
    · rw [hB.2.1 hma]
      unfold activeB
      have hh : y*(n-b)-x*(m-b)=(y-x)*(n-b)+x*(n-m) := by ring
      linarith

end
end ViramelisIV
#print axioms ViramelisIV.full_normal_order_bound
