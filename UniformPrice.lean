module
public import OptionSharp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section


open Set MeasureTheory
open scoped BigOperators ENNReal
namespace ViramelisIV
noncomputable section

def uniformFeeArea (T w : ℝ) : ℝ :=
  (volume (Icc 0 T ∩ Iio w)).toReal
def uniformFeeRate (T w : ℝ) : ℝ := uniformFeeArea T w/T

theorem uniform_fee_area (T w : ℝ) (hT : 0≤T) :
    uniformFeeArea T w = min T (max 0 w) := by
  unfold uniformFeeArea
  by_cases hw : w≤0
  · have he : Icc (0:ℝ) T ∩ Iio w = ∅ := by
      ext z
      simp only [mem_inter_iff,mem_Icc,mem_Iio,mem_empty_iff_false,iff_false]
      rintro ⟨⟨hz,_⟩,hzw⟩
      linarith
    rw [he,measure_empty,ENNReal.toReal_zero,max_eq_left hw,min_eq_right hT]
  · have hp : 0<w := lt_of_not_ge hw
    rw [max_eq_right hp.le]
    by_cases h : w≤T
    · have he : Icc (0:ℝ) T ∩ Iio w=Ico 0 w := by
        ext z
        simp only [mem_inter_iff,mem_Icc,mem_Iio,mem_Ico]
        constructor
        · rintro ⟨⟨hz,_⟩,hzw⟩
          exact ⟨hz,hzw⟩
        · rintro ⟨hz,hzw⟩
          exact ⟨⟨hz,le_trans hzw.le h⟩,hzw⟩
      rw [he,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal hp.le,min_eq_right h]
    · have ht : T<w := lt_of_not_ge h
      have he : Icc (0:ℝ) T ∩ Iio w=Icc 0 T := by
        ext z
        simp only [mem_inter_iff,mem_Icc,mem_Iio]
        constructor
        · exact And.left
        · intro hz
          exact ⟨hz,lt_of_le_of_lt hz.2 ht⟩
      rw [he,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hT,min_eq_left ht.le]

theorem uniform_fee_rate_exact (T w : ℝ) (hT : 0<T) (hw : 0≤w ∧ w≤T) :
    uniformFeeRate T w = w/T := by
  unfold uniformFeeRate
  rw [uniform_fee_area T w hT.le,max_eq_right hw.1,min_eq_right hw.2]

theorem fee_indicator_integral (T w : ℝ) (hT : 0≤T) :
    (∫ t in Icc (0:ℝ) T, (Iio w).indicator (fun _ => (1:ℝ)) t) = min T (max 0 w) := by
  rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  rw [setIntegral_const]
  simp only [smul_eq_mul,mul_one]
  rw [inter_comm]
  change uniformFeeArea T w = _
  exact uniform_fee_area T w hT

theorem finite_uniform_fee_rate {I : Type*} [Fintype I] (w v : I → ℝ)
    (T : ℝ) (hT : 0<T) (hv : ∀ i, 0≤v i ∧ v i≤T) :
    (∑ i,w i*uniformFeeRate T (v i)) = (∑ i,w i*v i)/T := by
  simp_rw [uniform_fee_rate_exact T _ hT (hv _)]
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem linked_option_cap (a c m : ℝ) (ha : 0≤a) (hc : 0≤c) (hm : 0≤m ∧ m≤1) :
    0≤optionValue ((1+a)/2) ((1-a)^2/8-c) m ∧
    optionValue ((1+a)/2) ((1-a)^2/8-c) m≤1/8 := by
  rw [← linked_option_identity a c m hm hc]
  constructor
  · exact le_max_left _ _
  · apply max_le (by norm_num)
    have h : max 0 (m-a)≤m := max_le hm.1 (by linarith)
    have hh := mul_le_mul_of_nonneg_left h (show 0≤1-m by linarith [hm.2])
    nlinarith [sq_nonneg (m-1/2)]

theorem linked_uniform_fee_invasion {I : Type*} [Fintype I] (w a c : I → ℝ)
    (m κ : ℝ) (ha : ∀ i, 0≤a i) (hc : ∀ i, 0≤c i) (hm : 0≤m ∧ m≤1) :
    κ < finiteOptionValue w (fun i => (1+a i)/2) (fun i => (1-a i)^2/8-c i) m ↔
      8*κ < ∑ i,w i*uniformFeeRate (1/8) (optionValue ((1+a i)/2) ((1-a i)^2/8-c i) m) := by
  rw [finite_uniform_fee_rate w _ (1/8) (by norm_num) (fun i => linked_option_cap _ _ _ (ha i) (hc i) hm)]
  unfold finiteOptionValue
  constructor <;> intro H <;> linarith

end
end ViramelisIV
#print axioms ViramelisIV.uniform_fee_area
#print axioms ViramelisIV.uniform_fee_rate_exact
#print axioms ViramelisIV.fee_indicator_integral
#print axioms ViramelisIV.finite_uniform_fee_rate
#print axioms ViramelisIV.linked_option_cap
#print axioms ViramelisIV.linked_uniform_fee_invasion
