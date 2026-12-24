module
public import MeasureExtensions
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


open scoped BigOperators
open MeasureTheory Set
namespace ViramelisIV
noncomputable section

def truncatedCoefficient (k j : ℕ) (z U V : ℝ) : ℝ :=
  if U<z then (k.choose j : ℝ)*(z-U)^(k-j)*V^j else 0

theorem raw_moment_expansion (k : ℕ) (z U V lam : ℝ) :
    rawMoment k z U V lam =
      ∑ j ∈ Finset.range (k+1), (-lam)^j*truncatedCoefficient k j z U V := by
  by_cases hu : U<z
  · unfold rawMoment truncatedCoefficient
    simp only [ite_eq_left hu]
    rw [show z-U-lam*V=(-lam*V)+(z-U) by ring,add_pow]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_pow]
    ring
  · unfold rawMoment truncatedCoefficient
    simp [hu]

theorem finite_moment_expansion {I : Type*} [Fintype I] (w U V : I → ℝ)
    (k : ℕ) (z lam : ℝ) :
    (∑ i,w i*rawMoment k z (U i) (V i) lam) =
      ∑ j ∈ Finset.range (k+1), (-lam)^j*(∑ i,w i*truncatedCoefficient k j z (U i) (V i)) := by
  simp_rw [raw_moment_expansion,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem measure_moment_expansion {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (U V : I → ℝ) (k : ℕ) (z lam : ℝ)
    (hi : ∀ j ∈ Finset.range (k+1), Integrable (fun i=>truncatedCoefficient k j z (U i) (V i)) μ) :
    (∫ i,rawMoment k z (U i) (V i) lam ∂μ) =
      ∑ j ∈ Finset.range (k+1), (-lam)^j*(∫ i,truncatedCoefficient k j z (U i) (V i) ∂μ) := by
  simp_rw [raw_moment_expansion]
  rw [integral_finsetSum _ (fun j hj => (hi j hj).const_mul _)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_const_mul]

theorem last_moment_coefficient (k : ℕ) (z U V : ℝ) :
    truncatedCoefficient k k z U V=if U<z then V^k else 0 := by
  unfold truncatedCoefficient
  simp

theorem truncated_coefficient_bound (k j : ℕ) (z U V : ℝ)
    (hz : z≤1) (hV : 0≤V ∧ V≤U) :
    0≤truncatedCoefficient k j z U V ∧ truncatedCoefficient k j z U V≤k.choose j := by
  unfold truncatedCoefficient
  by_cases hu : U<z
  · rw [ite_eq_left hu]
    have hZ : 0≤z-U ∧ z-U≤1 := ⟨by linarith, by linarith [hV.1,hV.2]⟩
    have hV1 : V≤1 := by linarith [hV.2]
    have hP : 0≤(z-U)^(k-j) ∧ (z-U)^(k-j)≤1 :=
      ⟨pow_nonneg hZ.1 _,pow_le_one₀ hZ.1 hZ.2⟩
    have hQ : 0≤V^j ∧ V^j≤1 := ⟨pow_nonneg hV.1 _,pow_le_one₀ hV.1 hV1⟩
    constructor
    · exact mul_nonneg (mul_nonneg (by positivity) hP.1) hQ.1
    · calc
        _ ≤ (k.choose j:ℝ)*1*1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP.2 (by positivity)) hQ.2 hQ.1 (by positivity)
        _ = _ := by ring
  · rw [ite_eq_right hu]
    exact ⟨le_rfl,by positivity⟩

theorem measure_expansion_error {I : Type*} [MeasurableSpace I] (μ : Measure I) (U V : I → ℝ)
    (k : ℕ) (hk : k≠0) (z lam : ℝ) (hz : z≤1) (hl : 0≤lam)
    (hV : ∀ i, 0≤V i ∧ V i≤U i)
    (hM : Integrable (fun i => truncatedMoment k z (U i) (V i) lam) μ)
    (hR : Integrable (fun i => rawMoment k z (U i) (V i) lam) μ)
    (hE : Integrable (fun i => edgeIndicator z (U i) lam) μ)
    (hC : ∀ j ∈ Finset.range (k+1), Integrable (fun i=>truncatedCoefficient k j z (U i) (V i)) μ) :
    |(∫ i,truncatedMoment k z (U i) (V i) lam ∂μ)-
      (∑ j ∈ Finset.range (k+1), (-lam)^j*(∫ i,truncatedCoefficient k j z (U i) (V i) ∂μ))| ≤
      lam^k*(∫ i,edgeIndicator z (U i) lam ∂μ) := by
  rw [← measure_moment_expansion μ U V k z lam hC]
  exact measure_moment_truncation μ U V k hk z lam hz hl hV hM hR hE

end
end ViramelisIV
#print axioms ViramelisIV.raw_moment_expansion
#print axioms ViramelisIV.finite_moment_expansion
#print axioms ViramelisIV.measure_moment_expansion
#print axioms ViramelisIV.last_moment_coefficient
#print axioms ViramelisIV.truncated_coefficient_bound
#print axioms ViramelisIV.measure_expansion_error
