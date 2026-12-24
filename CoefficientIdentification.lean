module
public import MomentExpansion

@[expose] public section


open scoped BigOperators Topology
open Filter
namespace ViramelisIV
noncomputable section

def evalCoefficients (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => a 0
  | n+1 => fun x => a 0+x*evalCoefficients (fun j=>a (j+1)) n x

theorem eval_coefficients_sum (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    evalCoefficients a n x=∑ j ∈ Finset.range (n+1), a j*x^j := by
  induction n generalizing a with
  | zero => simp [evalCoefficients]
  | succ n ih =>
    change a 0+x*evalCoefficients (fun j=>a (j+1)) n x = _
    rw [ih]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [Finset.mul_sum]
    simp only [pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ]
    ring

theorem eval_coefficients_continuous (a : ℕ → ℝ) (n : ℕ) :
    Continuous (evalCoefficients a n) := by
  induction n generalizing a with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun x => a 0+x*evalCoefficients (fun j=>a (j+1)) n x)
    exact continuous_const.add (continuous_id.mul (ih _))

theorem eval_coefficients_zero (a : ℕ → ℝ) (n : ℕ) : evalCoefficients a n 0=a 0 := by
  cases n <;> simp [evalCoefficients]

theorem coefficient_zero (a : ℕ → ℝ) (n : ℕ) (lam err : ℕ → ℝ)
    (_hl : ∀ i, 0<lam i) (hlim : Tendsto lam atTop (𝓝 0))
    (hErr : Tendsto err atTop (𝓝 0))
    (hb : ∀ i, |evalCoefficients a n (lam i)|≤(lam i)^n*err i) :
    a 0=0 := by
  have hc : Tendsto (fun i=>evalCoefficients a n (lam i)) atTop (𝓝 (a 0)) := by
    have H := ((eval_coefficients_continuous a n).continuousAt.tendsto).comp hlim
    rw [eval_coefficients_zero] at H
    exact H
  have hAbs : Tendsto (fun i=>|evalCoefficients a n (lam i)|) atTop (𝓝 |a 0|) := continuous_abs.continuousAt.tendsto.comp hc
  have hProd : Tendsto (fun i=>(lam i)^n*err i) atTop (𝓝 0) := by
    have h := (hlim.pow n).mul hErr
    simpa using h
  have hAbs0 : Tendsto (fun i=>|evalCoefficients a n (lam i)|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hProd (fun i=>abs_nonneg _) hb
  exact abs_eq_zero.mp (tendsto_nhds_unique hAbs hAbs0)

theorem coefficient_vanishing (a : ℕ → ℝ) (n : ℕ) (lam err : ℕ → ℝ)
    (hl : ∀ i, 0<lam i) (hlim : Tendsto lam atTop (𝓝 0))
    (hErr : Tendsto err atTop (𝓝 0))
    (hb : ∀ i, |evalCoefficients a n (lam i)|≤(lam i)^n*err i) :
    ∀ j≤n, a j=0 := by
  induction n generalizing a with
  | zero =>
    intro j hj
    have he : j=0 := by omega
    subst j
    exact coefficient_zero a 0 lam err hl hlim hErr hb
  | succ n ih =>
    have h0 := coefficient_zero a (n+1) lam err hl hlim hErr hb
    have hb' : ∀ i, |evalCoefficients (fun j=>a (j+1)) n (lam i)|≤(lam i)^n*err i := by
      intro i
      have hh := hb i
      change |a 0+lam i*evalCoefficients (fun j=>a (j+1)) n (lam i)| ≤ _ at hh
      rw [h0,zero_add,abs_mul,abs_of_pos (hl i),pow_succ'] at hh
      apply le_of_mul_le_mul_left _ (hl i)
      nlinarith
    intro j hj
    by_cases hj0 : j=0
    · subst j
      exact h0
    · obtain ⟨k,hk⟩ : ∃ k : ℕ, j=k+1 := ⟨j-1,by omega⟩
      subst j
      exact ih (fun j=>a (j+1)) hb' k (by omega)

theorem coefficient_identification (a b : ℕ → ℝ) (n : ℕ) (lam err : ℕ → ℝ)
    (hl : ∀ i, 0<lam i) (hlim : Tendsto lam atTop (𝓝 0)) (hErr : Tendsto err atTop (𝓝 0))
    (hb : ∀ i, |(∑ j ∈ Finset.range (n+1), a j*(lam i)^j)-
      (∑ j ∈ Finset.range (n+1), b j*(lam i)^j)|≤(lam i)^n*err i) :
    ∀ j≤n, a j=b j := by
  have hh : ∀ i, |evalCoefficients (fun j=>a j-b j) n (lam i)|≤(lam i)^n*err i := by
    intro i
    rw [eval_coefficients_sum]
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    exact hb i
  intro j hj
  exact sub_eq_zero.mp (coefficient_vanishing _ n lam err hl hlim hErr hh j hj)

end
end ViramelisIV
#print axioms ViramelisIV.eval_coefficients_sum
#print axioms ViramelisIV.eval_coefficients_continuous
#print axioms ViramelisIV.eval_coefficients_zero
#print axioms ViramelisIV.coefficient_zero
#print axioms ViramelisIV.coefficient_vanishing
#print axioms ViramelisIV.coefficient_identification
