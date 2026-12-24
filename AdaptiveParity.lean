module
public import EscalationNash

@[expose] public section


open scoped BigOperators
namespace ViramelisIV

def TraceBits (d : ℕ) := Fin d → Bool

def bitParity {d : ℕ} (z : TraceBits d) : ℕ :=
  (∑ i, if z i then 1 else 0) % 2

def flipBit {d : ℕ} (i : Fin d) (z : TraceBits d) : TraceBits d :=
  fun j => if j=i then !z j else z j

theorem flip_involutive {d : ℕ} (i : Fin d) (z : TraceBits d) :
    flipBit i (flipBit i z)=z := by
  funext j
  by_cases h : j=i <;> simp [flipBit,h]

theorem flip_other {d : ℕ} (i j : Fin d) (z : TraceBits d) (h : j ≠ i) :
    flipBit i z j = z j := by simp [flipBit,h]

theorem parity_flip {d : ℕ} (i : Fin d) (z : TraceBits d) :
    bitParity (flipBit i z) = 1-bitParity z := by
  classical
  unfold bitParity
  have h : (∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, if flipBit i z j then 1 else 0) =
      ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, if z j then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [flip_other i j z (Finset.ne_of_mem_erase hj)]
  have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin d))
    (fun j => if flipBit i z j then 1 else 0) (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add (Finset.univ : Finset (Fin d))
    (fun j => if z j then 1 else 0) (Finset.mem_univ i)
  rw [← h1,← h2,h]
  cases hz : z i <;> simp [flipBit,hz] <;> omega

inductive AdaptiveQuery (d : ℕ) where
  | stop : AdaptiveQuery d
  | ask : Fin d → AdaptiveQuery d → AdaptiveQuery d → AdaptiveQuery d

def queryDepth {d : ℕ} : AdaptiveQuery d → ℕ
  | .stop => 0
  | .ask _ l r => 1+max (queryDepth l) (queryDepth r)

def observedTrace {d : ℕ} (z : TraceBits d) : AdaptiveQuery d → List (Fin d × Bool)
  | .stop => []
  | .ask i l r => (i,z i) :: (if z i then observedTrace z r else observedTrace z l)

def seen {d : ℕ} (t : List (Fin d × Bool)) : Finset (Fin d) :=
  (t.map Prod.fst).toFinset

theorem observed_length {d : ℕ} (z : TraceBits d) (t : AdaptiveQuery d) :
    (observedTrace z t).length ≤ queryDepth t := by
  induction t with
  | stop => simp [observedTrace,queryDepth]
  | ask i l r hl hr =>
    simp [observedTrace,queryDepth]
    split
    · have hh := le_trans hr (le_max_right (queryDepth l) (queryDepth r)); omega
    · have hh := le_trans hl (le_max_left (queryDepth l) (queryDepth r)); omega

theorem trace_flip_invariant {d : ℕ} (z : TraceBits d) (t : AdaptiveQuery d) (i : Fin d)
    (hi : i ∉ seen (observedTrace z t)) :
    observedTrace (flipBit i z) t = observedTrace z t := by
  induction t with
  | stop => rfl
  | ask j l r hl hr =>
    have hj : j ≠ i := by
      intro hji
      apply hi
      simp only [seen,observedTrace,List.map_cons,List.toFinset_cons,Finset.mem_insert]
      exact Or.inl hji.symm
    have hz : flipBit i z j = z j := flip_other i j z hj
    simp only [observedTrace,hz]
    cases h : z j
    · simp
      apply hl
      intro hm
      apply hi
      simp only [seen,observedTrace,h,Bool.false_eq_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert]
      exact Or.inr hm
    · simp
      apply hr
      intro hm
      apply hi
      simp only [seen,observedTrace,h,ite_true,List.map_cons,List.toFinset_cons,Finset.mem_insert]
      exact Or.inr hm

theorem trace_omits_coordinate {d : ℕ} (z : TraceBits d) (t : AdaptiveQuery d)
    (h : queryDepth t < d) : ∃ i : Fin d, i ∉ seen (observedTrace z t) := by
  classical
  have hc : (seen (observedTrace z t)).card ≤ (observedTrace z t).length := by
    unfold seen
    simpa using List.toFinset_card_le ((observedTrace z t).map Prod.fst)
  by_contra hn
  push Not at hn
  have he : seen (observedTrace z t) = Finset.univ := Finset.eq_univ_of_forall hn
  rw [he,Finset.card_univ,Fintype.card_fin] at hc
  have := observed_length z t
  omega

def traceFiber {d : ℕ} (t : AdaptiveQuery d) (s : List (Fin d × Bool)) (b : ℕ) :=
  {z : TraceBits d // observedTrace z t = s ∧ bitParity z = b}

noncomputable def traceParityEquiv {d : ℕ} (t : AdaptiveQuery d)
    (s : List (Fin d × Bool)) (i : Fin d) (hi : i ∉ seen s) :
    traceFiber t s 0 ≃ traceFiber t s 1 where
  toFun z := ⟨flipBit i z.val, by
    refine ⟨?_,?_⟩
    · rw [trace_flip_invariant z.val t i (by rwa [z.property.1]),z.property.1]
    · rw [parity_flip,z.property.2]⟩
  invFun z := ⟨flipBit i z.val, by
    refine ⟨?_,?_⟩
    · rw [trace_flip_invariant z.val t i (by rwa [z.property.1]),z.property.1]
    · rw [parity_flip,z.property.2]⟩
  left_inv z := Subtype.ext (flip_involutive i z.val)
  right_inv z := Subtype.ext (flip_involutive i z.val)

theorem adaptive_parity_balance {d : ℕ} (t : AdaptiveQuery d) (h : queryDepth t < d)
    (s : List (Fin d × Bool)) (z : TraceBits d) (hz : observedTrace z t=s) :
    Nat.card (traceFiber t s 0) = Nat.card (traceFiber t s 1) := by
  obtain ⟨i,hi⟩ := trace_omits_coordinate z t h
  rw [hz] at hi
  exact Nat.card_congr (traceParityEquiv t s i hi)

theorem unqueried_parity_ambiguity {d : ℕ} (z : TraceBits d) (t : AdaptiveQuery d)
    (h : queryDepth t < d) :
    ∃ z' : TraceBits d, observedTrace z' t = observedTrace z t ∧ bitParity z' ≠ bitParity z := by
  obtain ⟨i,hi⟩ := trace_omits_coordinate z t h
  refine ⟨flipBit i z,trace_flip_invariant z t i hi,?_⟩
  rw [parity_flip]
  unfold bitParity
  omega

end ViramelisIV
#print axioms ViramelisIV.flip_involutive
#print axioms ViramelisIV.flip_other
#print axioms ViramelisIV.parity_flip
#print axioms ViramelisIV.observed_length
#print axioms ViramelisIV.trace_flip_invariant
#print axioms ViramelisIV.trace_omits_coordinate
#print axioms ViramelisIV.adaptive_parity_balance
#print axioms ViramelisIV.unqueried_parity_ambiguity
