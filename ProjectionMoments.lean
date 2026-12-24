module
public import DemandProjection
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

def truncatedMoment (k : ℕ) (z U V lam : ℝ) : ℝ := (max 0 (z-U-lam*V))^k
def rawMoment (k : ℕ) (z U V lam : ℝ) : ℝ :=
  if U<z then (z-U-lam*V)^k else 0

def edgeIndicator (z U lam : ℝ) : ℝ := if z-lam≤U ∧ U<z then 1 else 0

theorem truncation_error_pointwise (k : ℕ) (hk : k≠0) (z U V lam : ℝ)
    (hz : z≤1) (hV : 0≤V ∧ V≤U) (hl : 0≤lam) :
    |truncatedMoment k z U V lam-rawMoment k z U V lam| ≤ lam^k*edgeIndicator z U lam := by
  unfold truncatedMoment rawMoment edgeIndicator
  by_cases hu : U<z
  · rw [ite_eq_left hu]
    by_cases h : 0≤z-U-lam*V
    · rw [max_eq_right h,sub_self,abs_zero]
      apply mul_nonneg (pow_nonneg hl _)
      split <;> norm_num
    · have hneg : z-U-lam*V<0 := lt_of_not_ge h
      have hv1 : V≤1 := by linarith [hV.2]
      have hp : lam*V≤lam := by nlinarith [mul_nonneg hl (show 0≤1-V by linarith)]
      have he : z-lam≤U := by linarith
      rw [ite_eq_left ⟨he,hu⟩,max_eq_left hneg.le,zero_pow hk,zero_sub,abs_neg,abs_pow,mul_one,abs_of_neg hneg]
      apply pow_le_pow_left₀ (by linarith) (by linarith)
  · rw [ite_eq_right hu]
    have h : z-U-lam*V≤0 := by nlinarith [mul_nonneg hl hV.1]
    rw [max_eq_left h,zero_pow hk,sub_zero,abs_zero]
    apply mul_nonneg (pow_nonneg hl _)
    split <;> norm_num

theorem finite_truncation_error {I : Type*} [Fintype I] (w U V : I → ℝ)
    (hw : probabilityVector w) (k : ℕ) (hk : k≠0) (z lam : ℝ) (hz : z≤1) (hl : 0≤lam)
    (hV : ∀ i, 0≤V i ∧ V i≤U i) :
    |(∑ i,w i*truncatedMoment k z (U i) (V i) lam)-
      (∑ i,w i*rawMoment k z (U i) (V i) lam)| ≤
      lam^k*(∑ i,w i*edgeIndicator z (U i) lam) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |w i*truncatedMoment k z (U i) (V i) lam-w i*rawMoment k z (U i) (V i) lam| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,w i*(lam^k*edgeIndicator z (U i) lam) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw.1 i)]
      exact mul_le_mul_of_nonneg_left (truncation_error_pointwise k hk z (U i) (V i) lam hz (hV i) hl) (hw.1 i)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

theorem finite_no_edge_exact {I : Type*} [Fintype I] (w U V : I → ℝ)
    (hw : probabilityVector w) (k : ℕ) (hk : k≠0) (z lam : ℝ) (hz : z≤1) (hl : 0≤lam)
    (hV : ∀ i, 0≤V i ∧ V i≤U i)
    (he : ∀ i, U i<z → U i<z-lam) :
    (∑ i,w i*truncatedMoment k z (U i) (V i) lam) =
      (∑ i,w i*rawMoment k z (U i) (V i) lam) := by
  have hh := finite_truncation_error w U V hw k hk z lam hz hl hV
  have hz' : ∑ i,w i*edgeIndicator z (U i) lam=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have H : ¬ (z-lam≤U i ∧ U i<z) := fun H => (not_lt_of_ge H.1) (he i H.2)
    unfold edgeIndicator
    rw [ite_eq_right H,mul_zero]
  rw [hz',mul_zero] at hh
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))

theorem finite_stable_estimand_pointwise (U V lam : ℝ)
    (hV : 0≤V ∧ V≤U) (hl : 0<lam) :
    max 0 (1-U)-max 0 (1-U-lam*V)=min (lam*V) (max 0 (1-U)) := by
  have hn := mul_nonneg hl.le hV.1
  by_cases hu : 1≤U
  · rw [max_eq_left (by linarith : 1-U≤0),max_eq_left (by linarith : 1-U-lam*V≤0),min_eq_right hn]
    ring
  · rw [max_eq_right (by linarith : 0≤1-U)]
    by_cases h : lam*V≤1-U
    · rw [max_eq_right (by linarith : 0≤1-U-lam*V),min_eq_left h]
      ring
    · rw [max_eq_left (by linarith : 1-U-lam*V≤0),min_eq_right (le_of_not_ge h)]
      ring

def responsiveMoment (U V : ℝ) : ℝ := if U<1 then V else 0

theorem stable_estimand_error (U V lam : ℝ)
    (hV : 0≤V ∧ V≤U) (hl : 0<lam) :
    0≤ responsiveMoment U V-(max 0 (1-U)-max 0 (1-U-lam*V))/lam ∧
    responsiveMoment U V-(max 0 (1-U)-max 0 (1-U-lam*V))/lam ≤ edgeIndicator 1 U lam := by
  rw [finite_stable_estimand_pointwise U V lam hV hl]
  unfold responsiveMoment edgeIndicator
  by_cases hu : U<1
  · rw [ite_eq_left hu,max_eq_right (by linarith : 0≤1-U)]
    by_cases h : lam*V≤1-U
    · rw [min_eq_left h,mul_comm lam V,mul_div_cancel_right₀ _ hl.ne',sub_self]
      constructor
      · exact le_rfl
      · split <;> norm_num
    · rw [min_eq_right (le_of_not_ge h)]
      have hv1 : V≤1 := by linarith [hV.2]
      have hp : lam*V≤lam := by nlinarith [mul_nonneg hl.le (show 0≤1-V by linarith)]
      have hh : 1-lam≤U := by linarith
      rw [ite_eq_left ⟨hh,hu⟩]
      constructor
      · rw [sub_nonneg,div_le_iff₀ hl]; nlinarith
      · have : 0≤(1-U)/lam := div_nonneg (by linarith) hl.le
        linarith
  · rw [ite_eq_right hu,ite_eq_right (fun h => hu h.2),max_eq_left (by linarith : 1-U≤0),min_eq_right (mul_nonneg hl.le hV.1),zero_div,sub_self]
    exact ⟨le_rfl,le_rfl⟩

theorem stable_estimand_finite {I : Type*} [Fintype I] (w U V : I → ℝ)
    (hw : probabilityVector w) (hV : ∀ i, 0≤V i ∧ V i≤U i) (lam : ℝ) (hl : 0<lam) :
    0≤(∑ i,w i*responsiveMoment (U i) (V i))-
      ((∑ i,w i*max 0 (1-U i))-(∑ i,w i*max 0 (1-U i-lam*V i)))/lam ∧
    (∑ i,w i*responsiveMoment (U i) (V i))-
      ((∑ i,w i*max 0 (1-U i))-(∑ i,w i*max 0 (1-U i-lam*V i)))/lam ≤
    ∑ i,w i*edgeIndicator 1 (U i) lam := by
  have he : (∑ i,w i*responsiveMoment (U i) (V i))-
      ((∑ i,w i*max 0 (1-U i))-(∑ i,w i*max 0 (1-U i-lam*V i)))/lam =
    ∑ i,w i*(responsiveMoment (U i) (V i)-(max 0 (1-U i)-max 0 (1-U i-lam*V i))/lam) := by
    rw [← Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he]
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hw.1 i) (stable_estimand_error _ _ _ (hV i) hl).1
  · apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (stable_estimand_error _ _ _ (hV i) hl).2 (hw.1 i)

end
end ViramelisIV
#print axioms ViramelisIV.truncation_error_pointwise
#print axioms ViramelisIV.finite_truncation_error
#print axioms ViramelisIV.finite_no_edge_exact
#print axioms ViramelisIV.finite_stable_estimand_pointwise
#print axioms ViramelisIV.stable_estimand_error
#print axioms ViramelisIV.stable_estimand_finite
