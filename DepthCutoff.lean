module
public import AdaptiveParity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


namespace ViramelisIV
noncomputable section

def geometricBenefit (δ θ : ℝ) (i : ℕ) : ℝ := δ*θ^(i-1)

def variableLoss (p : ℝ) (Δ : ℕ → ℝ) (d r : ℕ) : ℝ :=
  if d=0 then 0 else if d ≤ r then p-Δ d else p

def variableSender (p : ℝ) (Δ : ℕ → ℝ) (A : ℕ → ℝ) (d r : ℕ) : ℝ :=
  variableLoss p Δ d r - A d
def variableListener (p : ℝ) (Δ : ℕ → ℝ) (B : ℕ → ℝ) (d r : ℕ) : ℝ :=
  1-variableLoss p Δ d r - B r

theorem local_sender_initial (p : ℝ) (Δ : ℕ → ℝ) (A : ℕ → ℝ) :
    variableSender p Δ A 0 0 < variableSender p Δ A 1 0 ↔ A 1-A 0 < p := by
  simp [variableSender,variableLoss]
  constructor <;> intro h <;> linarith

theorem local_listener_step (p : ℝ) (Δ : ℕ → ℝ) (B : ℕ → ℝ)
    (i : ℕ) (hi : 0 < i) :
    variableListener p Δ B i (i-1) < variableListener p Δ B i i ↔ B i-B (i-1) < Δ i := by
  have hn : i ≠ 0 := by omega
  have hnot : ¬ i ≤ i-1 := by omega
  simp [variableListener,variableLoss,hn,hnot]
  constructor <;> intro h <;> linarith

theorem local_sender_step (p : ℝ) (Δ : ℕ → ℝ) (A : ℕ → ℝ)
    (i : ℕ) (hi : 0 < i) :
    variableSender p Δ A i i < variableSender p Δ A (i+1) i ↔ A (i+1)-A i < Δ i := by
  have hn : i ≠ 0 := by omega
  simp [variableSender,variableLoss,hn]
  constructor <;> intro h <;> linarith

theorem geometric_cutoff_log (δ θ b : ℝ) (hδ : 0 < δ)
    (hθ : 0 < θ) (ht : θ < 1) (hb : 0 < b) (k : ℕ) :
    b < δ*θ^k ↔ (k:ℝ) < Real.log (δ/b) / Real.log (1/θ) := by
  have hp : 0 < δ*θ^k := mul_pos hδ (pow_pos hθ _)
  rw [← Real.log_lt_log_iff hb hp,Real.log_mul hδ.ne' (pow_pos hθ _).ne',
    Real.log_pow,Real.log_div hδ.ne' hb.ne',one_div,Real.log_inv]
  have hlog : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ ht)
  rw [lt_div_iff₀ hlog]
  constructor <;> intro h <;> linarith

theorem geometric_cutoff_exact (δ θ b : ℝ) (hδ : 0 < δ)
    (hθ : 0 < θ) (ht : θ < 1) (hb : 0 < b) (i : ℕ) (hi : 0 < i) :
    b < geometricBenefit δ θ i ↔ i ≤ ⌈Real.log (δ/b) / Real.log (1/θ)⌉₊ := by
  rw [geometricBenefit,geometric_cutoff_log δ θ b hδ hθ ht hb,← Nat.lt_ceil]
  omega

theorem staircase_completed_depth (p δ θ b : ℝ) (B : ℕ → ℝ)
    (hδ : 0 < δ) (hθ : 0 < θ) (ht : θ < 1) (hb : 0 < b)
    (i : ℕ) (hi : 0 < i) (hcost : b ≤ B i-B (i-1))
    (hprofit : variableListener p (geometricBenefit δ θ) B i (i-1) <
      variableListener p (geometricBenefit δ θ) B i i) :
    i ≤ ⌈Real.log (δ/b) / Real.log (1/θ)⌉₊ := by
  apply (geometric_cutoff_exact δ θ b hδ hθ ht hb i hi).mp
  exact lt_of_le_of_lt hcost ((local_listener_step p _ B i hi).mp hprofit)

def noisyBitError (p eps : ℝ) (g0 g1 : Bool) : ℝ :=
  (if g0 then (1-p)*(1-eps) else p*eps) +
  (if g1 then (1-p)*eps else p*(1-eps))

theorem parity_full_optimal (p eps : ℝ) (_he : 0 ≤ eps) (hep : eps < p)
    (hp : p < 1/2) (g0 g1 : Bool) :
    eps ≤ noisyBitError p eps g0 g1 := by
  cases g0 <;> cases g1 <;> simp [noisyBitError] <;> nlinarith

theorem parity_full_achieves (p eps : ℝ) : noisyBitError p eps false true = eps := by
  simp [noisyBitError]
  ring

def uninformativeError (p θ : ℝ) : ℝ := (1-θ)*p + θ*(1-p)

theorem parity_partial_optimal (p θ : ℝ) (hp : p ≤ 1/2) (hθ : 0 ≤ θ) :
    p ≤ uninformativeError p θ := by
  unfold uninformativeError
  nlinarith [mul_nonneg hθ (show 0 ≤ 1-2*p by linarith)]

theorem parity_partial_achieves (p : ℝ) : uninformativeError p 0 = p := by
  simp [uninformativeError]

end
end ViramelisIV
#print axioms ViramelisIV.local_sender_initial
#print axioms ViramelisIV.local_listener_step
#print axioms ViramelisIV.local_sender_step
#print axioms ViramelisIV.geometric_cutoff_log
#print axioms ViramelisIV.geometric_cutoff_exact
#print axioms ViramelisIV.staircase_completed_depth
#print axioms ViramelisIV.parity_full_optimal
#print axioms ViramelisIV.parity_full_achieves
#print axioms ViramelisIV.parity_partial_optimal
#print axioms ViramelisIV.parity_partial_achieves
