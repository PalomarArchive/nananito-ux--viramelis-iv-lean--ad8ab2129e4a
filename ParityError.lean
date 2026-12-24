module
public import ParityScore

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

def uniformTraceScore {d : ℕ} (t : AdaptiveQuery d) (b : ℕ)
    (score : List (Fin d × Bool) → ℝ) : ℝ :=
  (∑ z : ParityClass d b, score (observedTrace z.val t)) /
    (Fintype.card (ParityClass d b) : ℝ)

theorem uniformTraceScore_range {d b : ℕ} (t : AdaptiveQuery d)
    (score : List (Fin d × Bool) → ℝ) (hs : ∀ s, 0 ≤ score s ∧ score s ≤ 1) :
    0 ≤ uniformTraceScore t b score ∧ uniformTraceScore t b score ≤ 1 := by
  classical
  unfold uniformTraceScore
  have hc : 0 ≤ (Fintype.card (ParityClass d b) : ℝ) := by positivity
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun z _=> (hs _).1) hc
  · by_cases h : (Fintype.card (ParityClass d b) : ℝ)=0
    · simp [h]
    · apply (div_le_iff₀ (lt_of_le_of_ne hc (Ne.symm h))).mpr
      simpa using (Finset.sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset (ParityClass d b))) => (hs _).2) :
        (∑ z : ParityClass d b, score (observedTrace z.val t)) ≤ ∑ _ : ParityClass d b, (1:ℝ))

def parityGuessErr {d : ℕ} (p e : ℝ) (t : AdaptiveQuery d)
    (score : List (Fin d × Bool) → ℝ) : ℝ :=
  (1-p)*((1-e)*uniformTraceScore t 0 score+e*uniformTraceScore t 1 score) +
    p*((1-e)*(1-uniformTraceScore t 1 score)+e*(1-uniformTraceScore t 0 score))

theorem partial_parity_guess_error {d r : ℕ} (t : AdaptiveQuery d) (p e : ℝ)
    (hr : r < d) (hb : ∀ z, (seen (observedTrace z t)).card ≤ r)
    (hp : 0 ≤ p ∧ p ≤ 1/2) (score : List (Fin d × Bool) → ℝ)
    (hs : ∀ s, 0 ≤ score s ∧ score s ≤ 1) :
    p ≤ parityGuessErr p e t score := by
  have he : uniformTraceScore t 0 score = uniformTraceScore t 1 score :=
    arbitrary_budget_uniform_score_same t hr hb score
  have hq := (uniformTraceScore_range (b:=1) t score hs).1
  unfold parityGuessErr
  rw [he]
  nlinarith [mul_nonneg (show 0≤1-2*p by linarith [hp.2]) hq]

theorem partial_parity_follow_command {d : ℕ} (t : AdaptiveQuery d) (p e : ℝ) :
    parityGuessErr p e t (fun _=>0)=p := by
  simp [parityGuessErr,uniformTraceScore]

theorem randomized_partial_parity_bound {d r : ℕ} {ι : Type*} [Fintype ι]
    (trees : ι → AdaptiveQuery d) (score : ι → List (Fin d × Bool) → ℝ)
    (w : ι → ℝ) (p e : ℝ)
    (hr : r<d) (hb : ∀ j z, (seen (observedTrace z (trees j))).card ≤ r)
    (hp : 0≤p ∧ p≤1/2) (hs : ∀ j s, 0≤score j s ∧ score j s≤1)
    (hw : ∀ j, 0≤w j) (hn : ∑ j,w j=1) :
    p ≤ ∑ j,w j * parityGuessErr p e (trees j) (score j) := by
  classical
  calc
    p = (∑ j,w j) * p := by rw [hn,one_mul]
    _ = ∑ j,w j*p := Finset.sum_mul _ _ _
    _ ≤ ∑ j,w j*parityGuessErr p e (trees j) (score j) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (partial_parity_guess_error (trees j) p e hr (hb j) hp (score j) (hs j)) (hw j)

theorem randomized_partial_parity_attainment {d : ℕ} {ι : Type*} [Fintype ι]
    (trees : ι → AdaptiveQuery d) (w : ι → ℝ) (p e : ℝ) (hn : ∑ j,w j=1) :
    (∑ j,w j*parityGuessErr p e (trees j) (fun _=>0))=p := by
  simp only [partial_parity_follow_command,← Finset.sum_mul,hn,one_mul]

end
end ViramelisIV
#print axioms ViramelisIV.uniformTraceScore_range
#print axioms ViramelisIV.partial_parity_guess_error
#print axioms ViramelisIV.partial_parity_follow_command
#print axioms ViramelisIV.randomized_partial_parity_bound
#print axioms ViramelisIV.randomized_partial_parity_attainment
