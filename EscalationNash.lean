module
public import EscalationEquilibrium

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

def senderMatrix (n : ℕ) (p eps α : ℝ) (d r : Fin (n+2)) : ℝ :=
  senderPayoff p eps α d.val r.val
def listenerMatrix (n : ℕ) (p eps β : ℝ) (d r : Fin (n+2)) : ℝ :=
  listenerPayoff p eps β d.val r.val

def mixedNash {A B : Type*} [Fintype A] [Fintype B] (U V : A → B → ℝ)
    (u : A → ℝ) (v : B → ℝ) : Prop :=
  probabilityVector u ∧ probabilityVector v ∧
  (∀ a, rowValue U v a ≤ gameValue U u v) ∧
  (∀ b, colValue V u b ≤ gameValue V u v)

theorem sender_row_shift (n : ℕ) (p eps α β : ℝ)
    (v : Fin (n+2) → ℝ) (d : Fin (n+2)) :
    rowValue (finiteEscalation n p eps α β) v d =
    rowValue (senderMatrix n p eps α) v d + ∑ r, v r * (β*r.val) := by
  unfold rowValue
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  unfold finiteEscalation escalationGame senderMatrix senderPayoff
  ring

theorem sender_game_shift (n : ℕ) (p eps α β : ℝ)
    (u v : Fin (n+2) → ℝ) (hu : probabilityVector u) :
    gameValue (finiteEscalation n p eps α β) u v =
    gameValue (senderMatrix n p eps α) u v + ∑ r, v r * (β*r.val) := by
  unfold gameValue
  simp_rw [sender_row_shift,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,hu.2,one_mul]

theorem listener_col_shift (n : ℕ) (p eps α β : ℝ)
    (u : Fin (n+2) → ℝ) (r : Fin (n+2)) :
    colValue (finiteEscalation n p eps α β) u r =
    (∑ d, u d * (1-α*d.val)) - colValue (listenerMatrix n p eps β) u r := by
  unfold colValue
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold finiteEscalation escalationGame listenerMatrix listenerPayoff
  ring

theorem listener_game_shift (n : ℕ) (p eps α β : ℝ)
    (u v : Fin (n+2) → ℝ) (hv : probabilityVector v) :
    gameValue (finiteEscalation n p eps α β) u v =
    (∑ d, u d * (1-α*d.val)) - gameValue (listenerMatrix n p eps β) u v := by
  rw [game_value_columns,game_value_columns (listenerMatrix n p eps β)]
  simp_rw [listener_col_shift,mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,hv.2,one_mul]

theorem escalation_nash_iff_saddle (n : ℕ) (p eps α β : ℝ)
    (u v : Fin (n+2) → ℝ) :
    mixedNash (senderMatrix n p eps α) (listenerMatrix n p eps β) u v ↔
      saddle (finiteEscalation n p eps α β) u v := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_,?_⟩
    · intro a
      rw [sender_row_shift,sender_game_shift _ _ _ _ _ _ _ h.1]
      have hh := h.2.2.1 a
      linarith
    · intro b
      rw [listener_game_shift _ _ _ _ _ _ _ h.2.1,listener_col_shift]
      exact sub_le_sub_left (h.2.2.2 b) _
  · intro h
    refine ⟨h.1,h.2.1,?_,?_⟩
    · intro a
      have hh := h.2.2.1 a
      rw [sender_row_shift,sender_game_shift _ _ _ _ _ _ _ h.1] at hh
      linarith
    · intro b
      have hh := h.2.2.2 b
      rw [listener_game_shift _ _ _ _ _ _ _ h.2.1,listener_col_shift] at hh
      linarith

theorem escalation_unique_nash (n : ℕ) (p eps α β : ℝ)
    (hp : eps < p) (hα : 0 < α) (hae : α < eps)
    (hβ : 0 < β) (ha : (n:ℝ)*α < p-eps) (hb : (n+1)*β < p-eps)
    (u v : Fin (n+2) → ℝ) :
    mixedNash (senderMatrix n p eps α) (listenerMatrix n p eps β) u v ↔
    u=dWeights n p eps β ∧ v=rWeights n p eps α := by
  rw [escalation_nash_iff_saddle]
  constructor
  · exact unique_escalation_saddle n p eps α β hp hα hae hβ ha hb u v
  · rintro ⟨rfl,rfl⟩
    exact proposed_saddle n p eps α β hp hα hae hβ ha hb

theorem fin_level_sum (n : ℕ) : (∑ i : Fin n, (i.val:ℝ)) = n*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ]
    rw [ih]
    ring

theorem levelWeights_mean (n : ℕ) (k : Fin (n+2)) (q : ℝ) :
    ∑ i, levelWeights n k q i * i.val =
      q*(n+2)*(n+1)/2 + (1-(n+1)*q)*k.val := by
  classical
  unfold levelWeights
  simp_rw [add_mul,Finset.sum_add_distrib]
  have h : (∑ i : Fin (n+2), (if i=0 then 0 else q)*i.val) =
      q*(n+2)*(n+1)/2 := by
    calc
      _ = ∑ i : Fin (n+2), q*i.val := by
        apply Finset.sum_congr rfl
        intro i hi
        split <;> simp_all
      _ = _ := by
        rw [← Finset.mul_sum,fin_level_sum]
        push_cast
        ring
  rw [h]
  congr 1
  calc
    _ = ∑ i : Fin (n+2), if i=k then (1-(n+1)*q)*k.val else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      split <;> simp_all [add_mul]
    _ = _ := by simp [add_mul]

theorem sender_expected_depth (n : ℕ) (p eps β : ℝ) :
    ∑ i, dWeights n p eps β i * i.val = 1+ β/(p-eps)*(n+1)*n/2 := by
  rw [dWeights,levelWeights_mean]
  simp
  ring

theorem listener_expected_depth (n : ℕ) (p eps α : ℝ) :
    ∑ i, rWeights n p eps α i * i.val = (n+1)- α/(p-eps)*(n+1)*n/2 := by
  rw [rWeights,levelWeights_mean]
  simp
  ring

end
end ViramelisIV
#print axioms ViramelisIV.sender_row_shift
#print axioms ViramelisIV.sender_game_shift
#print axioms ViramelisIV.listener_col_shift
#print axioms ViramelisIV.listener_game_shift
#print axioms ViramelisIV.escalation_nash_iff_saddle
#print axioms ViramelisIV.escalation_unique_nash
#print axioms ViramelisIV.fin_level_sum
#print axioms ViramelisIV.levelWeights_mean
#print axioms ViramelisIV.sender_expected_depth
#print axioms ViramelisIV.listener_expected_depth
