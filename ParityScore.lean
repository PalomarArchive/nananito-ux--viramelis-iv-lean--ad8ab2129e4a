module
public import AdaptiveParity
public import DepthCutoff

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

def ParityClass (d b : ℕ) := {z : TraceBits d // bitParity z = b}

instance (d b : ℕ) : Fintype (ParityClass d b) := by
  classical
  unfold ParityClass TraceBits
  infer_instance

theorem distinct_budget_omits {d : ℕ} (t : AdaptiveQuery d) (r : ℕ)
    (hr : r < d) (hb : ∀ z, (seen (observedTrace z t)).card ≤ r)
    (z : TraceBits d) : ∃ i : Fin d, i ∉ seen (observedTrace z t) := by
  classical
  by_contra hn
  push Not at hn
  have he : seen (observedTrace z t) = Finset.univ := Finset.eq_univ_of_forall hn
  have hz := hb z
  rw [he,Finset.card_univ,Fintype.card_fin] at hz
  omega

variable {d : ℕ} (t : AdaptiveQuery d)
variable (h : ∀ s : List (Fin d × Bool), (∃ z, observedTrace z t = s) → ∃ i : Fin d, i ∉ seen s)

def chosenOmitted (s : List (Fin d × Bool)) (hs : ∃ z, observedTrace z t = s) : Fin d :=
  Classical.choose (h s hs)

theorem chosenOmitted_not_seen (s : List (Fin d × Bool)) (hs : ∃ z, observedTrace z t = s) :
    chosenOmitted t h s hs ∉ seen s := Classical.choose_spec (h s hs)

def traceFlip (z : TraceBits d) : TraceBits d :=
  flipBit (chosenOmitted t h (observedTrace z t) ⟨z,rfl⟩) z

theorem traceFlip_same_trace (z : TraceBits d) : observedTrace (traceFlip t h z) t = observedTrace z t := by
  unfold traceFlip
  apply trace_flip_invariant
  exact chosenOmitted_not_seen t h _ _

theorem traceFlip_parity (z : TraceBits d) : bitParity (traceFlip t h z) = 1-bitParity z := parity_flip _ _

theorem traceFlip_involutive (z : TraceBits d) : traceFlip t h (traceFlip t h z) = z := by
  have ht := traceFlip_same_trace t h z
  have hc : ∀ (s s' : List (Fin d × Bool)) (hs : ∃ w, observedTrace w t = s)
      (hs' : ∃ w, observedTrace w t = s'), s=s' →
      chosenOmitted t h s hs = chosenOmitted t h s' hs' := by
    intro s s' hs hs' hh
    subst s'
    rfl
  change flipBit (chosenOmitted t h (observedTrace (traceFlip t h z) t) ⟨traceFlip t h z,rfl⟩)
    (traceFlip t h z) = z
  rw [hc _ _ _ ⟨z,rfl⟩ ht]
  exact flip_involutive _ _

def parityTraceEquiv : ParityClass d 0 ≃ ParityClass d 1 where
  toFun z := ⟨traceFlip t h z.val, by rw [traceFlip_parity,z.property]⟩
  invFun z := ⟨traceFlip t h z.val, by rw [traceFlip_parity,z.property]⟩
  left_inv z := Subtype.ext (traceFlip_involutive t h z.val)
  right_inv z := Subtype.ext (traceFlip_involutive t h z.val)

include h in
theorem parity_uniform_score_same (score : List (Fin d × Bool) → ℝ) :
    (∑ z : ParityClass d 0, score (observedTrace z.val t)) /
      (Fintype.card (ParityClass d 0) : ℝ) =
    (∑ z : ParityClass d 1, score (observedTrace z.val t)) /
      (Fintype.card (ParityClass d 1) : ℝ) := by
  classical
  have hc := Fintype.card_congr (parityTraceEquiv t h)
  rw [hc]
  congr 1
  apply Fintype.sum_equiv (parityTraceEquiv t h)
  intro z
  exact congrArg score (traceFlip_same_trace t h z.val).symm

theorem arbitrary_budget_uniform_score_same {r : ℕ} (hr : r < d)
    (hb : ∀ z, (seen (observedTrace z t)).card ≤ r)
    (score : List (Fin d × Bool) → ℝ) :
    (∑ z : ParityClass d 0, score (observedTrace z.val t)) /
      (Fintype.card (ParityClass d 0) : ℝ) =
    (∑ z : ParityClass d 1, score (observedTrace z.val t)) /
      (Fintype.card (ParityClass d 1) : ℝ) := by
  apply parity_uniform_score_same t _ score
  intro s hs
  obtain ⟨z,hz⟩ := hs
  rw [← hz]
  exact distinct_budget_omits t r hr hb z

end
end ViramelisIV
#print axioms ViramelisIV.distinct_budget_omits
#print axioms ViramelisIV.chosenOmitted_not_seen
#print axioms ViramelisIV.traceFlip_same_trace
#print axioms ViramelisIV.traceFlip_parity
#print axioms ViramelisIV.traceFlip_involutive
#print axioms ViramelisIV.parity_uniform_score_same
#print axioms ViramelisIV.arbitrary_budget_uniform_score_same
