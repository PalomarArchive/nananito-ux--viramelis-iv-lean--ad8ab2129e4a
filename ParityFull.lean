module
public import ParityError

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

theorem parityClass_zero_positive (d : ℕ) :
    0 < Fintype.card (ParityClass d 0) := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨fun _=>false, by simp [bitParity]⟩⟩

theorem parityClass_one_positive (d : ℕ) (hd : 0<d) :
    0 < Fintype.card (ParityClass d 1) := by
  apply Fintype.card_pos_iff.mpr
  let i : Fin d := ⟨0,hd⟩
  let z : TraceBits d := fun _=>false
  refine ⟨⟨flipBit i z,?_⟩⟩
  rw [parity_flip]
  simp [bitParity,z]

theorem parity_any_score_error {d : ℕ} (p e : ℝ) (t : AdaptiveQuery d)
    (score : List (Fin d × Bool) → ℝ) (hs : ∀ s, 0≤score s ∧ score s≤1)
    (_he : 0≤e) (hep : e<p) (hp : p<1/2) :
    e ≤ parityGuessErr p e t score := by
  have h0 := uniformTraceScore_range (b:=0) t score hs
  have h1 := uniformTraceScore_range (b:=1) t score hs
  have hA : 0≤1-p-e := by linarith
  have hB : 0≤p-e := by linarith
  unfold parityGuessErr
  nlinarith [mul_nonneg hA h0.1, mul_nonneg hB (sub_nonneg.mpr h1.2)]

def fullVectorScore {d : ℕ} (b : ℕ) (score : TraceBits d → ℝ) : ℝ :=
  (∑ z : ParityClass d b, score z.val) / (Fintype.card (ParityClass d b) : ℝ)

def fullParityGuess {d : ℕ} (z : TraceBits d) : ℝ := if bitParity z=1 then 1 else 0

theorem fullVectorScore_parity_zero (d : ℕ) :
    fullVectorScore 0 (@fullParityGuess d)=0 := by
  classical
  unfold fullVectorScore
  have he : (∑ z : ParityClass d 0, fullParityGuess z.val)=0 := by
    apply Finset.sum_eq_zero
    intro z _
    simp [fullParityGuess,z.property]
  rw [he,zero_div]

theorem fullVectorScore_parity_one (d : ℕ) (hd : 0<d) :
    fullVectorScore 1 (@fullParityGuess d)=1 := by
  classical
  unfold fullVectorScore
  have he : (∑ z : ParityClass d 1, fullParityGuess z.val) = ∑ _ : ParityClass d 1, (1:ℝ) := by
    apply Finset.sum_congr rfl
    intro z _
    simp [fullParityGuess,z.property]
  rw [he]
  simp [ne_of_gt (parityClass_one_positive d hd)]

theorem full_vector_exact_error (d : ℕ) (hd : 0<d) (p e : ℝ) :
    (1-p)*((1-e)*fullVectorScore 0 (@fullParityGuess d)+e*fullVectorScore 1 (@fullParityGuess d))+
      p*((1-e)*(1-fullVectorScore 1 (@fullParityGuess d))+e*(1-fullVectorScore 0 (@fullParityGuess d)))=e := by
  rw [fullVectorScore_parity_zero,fullVectorScore_parity_one d hd]
  ring

theorem uniform_command_independent (b : Bool) (f : Bool → ℝ) :
    ((f (false ^^ b) + f (true ^^ b))/2) = (f false+f true)/2 := by
  cases b <;> simp [add_comm]

end
end ViramelisIV
#print axioms ViramelisIV.parityClass_zero_positive
#print axioms ViramelisIV.parityClass_one_positive
#print axioms ViramelisIV.parity_any_score_error
#print axioms ViramelisIV.fullVectorScore_parity_zero
#print axioms ViramelisIV.fullVectorScore_parity_one
#print axioms ViramelisIV.full_vector_exact_error
#print axioms ViramelisIV.uniform_command_independent
