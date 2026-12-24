module
public import MixedGame

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

def levelWeights (n : ℕ) (k : Fin (n+2)) (q : ℝ) (i : Fin (n+2)) : ℝ :=
  (if i=0 then 0 else q) + if i=k then 1-(n+1)*q else 0

theorem levelWeights_sum (n : ℕ) (k : Fin (n+2)) (q : ℝ) :
    ∑ i, levelWeights n k q i = 1 := by
  classical
  unfold levelWeights
  rw [Finset.sum_add_distrib]
  have h : (∑ i : Fin (n+2), if i = 0 then 0 else q) = (n+1)*q := by
    calc
      _ = ∑ i : Fin (n+2), (q - if i = 0 then q else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        split <;> simp_all
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp
        ring
  rw [h]
  simp

theorem levelWeights_probability (n : ℕ) (k : Fin (n+2)) (q : ℝ)
    (hq : 0 ≤ q) (hk : (n+1)*q ≤ 1) : probabilityVector (levelWeights n k q) := by
  refine ⟨?_,levelWeights_sum n k q⟩
  intro i
  unfold levelWeights
  split <;> split <;> linarith

theorem levelWeights_positive (n : ℕ) (k : Fin (n+2)) (q : ℝ)
    (hq : 0 < q) (hk : (n:ℝ)*q < 1)
    (i : Fin (n+2)) (hi : i ≠ 0) : 0 < levelWeights n k q i := by
  unfold levelWeights
  rw [ite_eq_right hi]
  split <;> linarith

theorem levelWeights_nonnegative (n : ℕ) (k : Fin (n+2)) (q : ℝ)
    (hq : 0 < q) (hk : (n:ℝ)*q < 1) (hk0 : k ≠ 0) :
    probabilityVector (levelWeights n k q) := by
  refine ⟨?_,levelWeights_sum n k q⟩
  intro i
  by_cases hi : i=0
  · subst i
    simp [levelWeights,Ne.symm hk0]
  · exact (levelWeights_positive n k q hq hk i hi).le

def dWeights (n : ℕ) (p eps β : ℝ) : Fin (n+2) → ℝ :=
  levelWeights n ⟨1,by omega⟩ (β/(p-eps))
def rWeights (n : ℕ) (p eps α : ℝ) : Fin (n+2) → ℝ :=
  levelWeights n ⟨n+1,by omega⟩ (α/(p-eps))

def finiteEscalation (n : ℕ) (p eps α β : ℝ) (d r : Fin (n+2)) : ℝ :=
  escalationGame p eps α β d.val r.val

theorem sender_first_expected (n : ℕ) (p eps α β : ℝ)
    (hp : eps ≤ p) (hα : α < eps)
    (v : Fin (n+2) → ℝ) (hv : probabilityVector v) :
    rowValue (finiteEscalation n p eps α β) v 0 <
    rowValue (finiteEscalation n p eps α β) v ⟨1,by omega⟩ := by
  have he : 0 < eps-α := by linarith
  have hh : ∀ r : Fin (n+2), eps-α ≤
      finiteEscalation n p eps α β ⟨1,by omega⟩ r -
      finiteEscalation n p eps α β 0 r := by
    intro r
    simp only [finiteEscalation,Fin.val_zero,escalationGame,loss,Nat.cast_zero,Nat.cast_one]
    simp only [one_ne_zero,ite_false,ite_true, mul_zero, mul_one]
    split <;> linarith
  have hl := weighted_lower v (fun r => finiteEscalation n p eps α β ⟨1,by omega⟩ r -
      finiteEscalation n p eps α β 0 r) hv (eps-α) hh
  simp only [mul_sub,Finset.sum_sub_distrib] at hl
  unfold rowValue
  linarith

theorem positive_rows_constant (n : ℕ) (p eps α β : ℝ)
    (v : Fin (n+2) → ℝ) (hv : probabilityVector v)
    (he : ∀ d : Fin (n+2), 0 < d.val → d.val < n+1 → (p-eps)*v d=α)
    (d : Fin (n+2)) (hd : 0 < d.val) :
    rowValue (finiteEscalation n p eps α β) v d =
    rowValue (finiteEscalation n p eps α β) v ⟨1,by omega⟩ := by
  have hh : ∀ k : ℕ, ∀ hk : k+1 < n+2,
      rowValue (finiteEscalation n p eps α β) v ⟨k+1,hk⟩ =
      rowValue (finiteEscalation n p eps α β) v ⟨1,by omega⟩ := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hk' : k+1 < n+2 := by omega
      have hd' : k+1 < n+1 := by omega
      have h := sender_adjacent_expected (n+2) (k+1) (by omega) hk' p eps α β v hv
      have hval := he ⟨k+1,hk'⟩ (by simp) hd'
      change rowValue (finiteEscalation n p eps α β) v ⟨k+1+1,hk⟩ -
        rowValue (finiteEscalation n p eps α β) v ⟨k+1,hk'⟩ = _ at h
      rw [hval,sub_self] at h
      exact (sub_eq_zero.mp h).trans (ih hk')
  obtain ⟨k,hk⟩ : ∃ k : ℕ, d.val = k+1 := ⟨d.val-1,by omega⟩
  have h : d = ⟨k+1,by omega⟩ := Fin.ext hk
  rw [h]
  exact hh k _

theorem positive_cols_constant (n : ℕ) (p eps α β : ℝ)
    (u : Fin (n+2) → ℝ) (hu : probabilityVector u)
    (he : ∀ d : Fin (n+2), 1 < d.val → (p-eps)*u d=β)
    (r : Fin (n+2)) (hr : 0 < r.val) :
    colValue (finiteEscalation n p eps α β) u r =
    colValue (finiteEscalation n p eps α β) u ⟨1,by omega⟩ := by
  have hh : ∀ k : ℕ, ∀ hk : k+1 < n+2,
      colValue (finiteEscalation n p eps α β) u ⟨k+1,hk⟩ =
      colValue (finiteEscalation n p eps α β) u ⟨1,by omega⟩ := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hk' : k+1 < n+2 := by omega
      have h := listener_adjacent_expected (n+2) (k+1) hk p eps α β u hu
      have hval := he ⟨k+1+1,hk⟩ (by simp)
      change colValue (finiteEscalation n p eps α β) u ⟨k+1+1,hk⟩ -
        colValue (finiteEscalation n p eps α β) u ⟨k+1,hk'⟩ = _ at h
      rw [hval,sub_self] at h
      exact (sub_eq_zero.mp h).trans (ih hk')
  obtain ⟨k,hk⟩ : ∃ k : ℕ, r.val = k+1 := ⟨r.val-1,by omega⟩
  have h : r = ⟨k+1,by omega⟩ := Fin.ext hk
  rw [h]
  exact hh k _

theorem weights_zero (n : ℕ) (p eps α β : ℝ) :
    dWeights n p eps β 0 = 0 ∧ rWeights n p eps α 0 = 0 := by
  have h1 : (0 : Fin (n+2)) ≠ ⟨1,by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
  have hn : (0 : Fin (n+2)) ≠ ⟨n+1,by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
  simp [dWeights,rWeights,levelWeights,hn]

theorem proposed_saddle (n : ℕ) (p eps α β : ℝ)
    (hp : eps < p) (hα : 0 < α) (hae : α < eps)
    (hβ : 0 < β) (ha : (n:ℝ)*α < p-eps) (hb : (n+1)*β < p-eps) :
    saddle (finiteEscalation n p eps α β) (dWeights n p eps β) (rWeights n p eps α) := by
  let W := finiteEscalation n p eps α β
  let u := dWeights n p eps β
  let v := rWeights n p eps α
  have hdiff : 0 < p-eps := sub_pos.mpr hp
  have hu : probabilityVector u := by
    apply levelWeights_nonnegative
    · exact div_pos hβ hdiff
    · rw [← mul_div_assoc,div_lt_iff₀ hdiff]
      nlinarith
    · intro h
      have := congrArg Fin.val h
      simp at this
  have hv : probabilityVector v := by
    apply levelWeights_nonnegative
    · exact div_pos hα hdiff
    · rw [← mul_div_assoc,div_lt_iff₀ hdiff]
      simpa using ha
    · intro h
      have := congrArg Fin.val h
      simp at this
  have hz := weights_zero n p eps α β
  have hr : ∀ d : Fin (n+2), 0 < d.val → d.val < n+1 → (p-eps)*v d = α := by
    intro d hd hdn
    have h0 : d ≠ 0 := fun h => by subst d; simp at hd
    have hk : d ≠ ⟨n+1,by omega⟩ := fun h => by have hh := congrArg Fin.val h; simp at hh; omega
    simp [v,rWeights,levelWeights,h0,hk]
    field_simp
  have hc : ∀ d : Fin (n+2), 1 < d.val → (p-eps)*u d = β := by
    intro d hd
    have h0 : d ≠ 0 := fun h => by subst d; simp at hd
    have hk : d ≠ (1 : Fin (n+2)) := fun h => by have hh := congrArg Fin.val h; simp at hh; omega
    simp [u,dWeights,levelWeights,h0,hk]
    field_simp
  have hrows := positive_rows_constant n p eps α β v hv hr
  have hcols := positive_cols_constant n p eps α β u hu hc
  have hrow0 := sender_first_expected n p eps α β hp.le hae v hv
  have hcol0 : colValue W u ⟨1,by omega⟩ < colValue W u 0 := by
    have hh := listener_adjacent_expected (n+2) 0 (by omega) p eps α β u hu
    change colValue W u ⟨1,by omega⟩ - colValue W u 0 = _ at hh
    have h1 : u ⟨1,by omega⟩ = 1-(n:ℝ)*(β/(p-eps)) := by
      simp [u,dWeights,levelWeights]
      ring
    rw [h1] at hh
    have he : (p-eps)*(β/(p-eps))=β := by field_simp
    have hprod : (p-eps)*(1-(n:ℝ)*(β/(p-eps))) = p-eps-(n:ℝ)*β := by
      calc
        _ = p-eps-(n:ℝ)*((p-eps)*(β/(p-eps))) := by ring
        _ = _ := by rw [he]
    rw [hprod] at hh
    linarith
  have hgv : gameValue W u v = rowValue W v ⟨1,by omega⟩ := by
    unfold gameValue
    calc
      _ = ∑ a, u a * rowValue W v ⟨1,by omega⟩ := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : a=0
        · subst a
          rw [show u 0=0 from hz.1]
          simp
        · rw [hrows a (Nat.pos_of_ne_zero (fun hh => h (Fin.ext hh)))]
      _ = _ := by rw [← Finset.sum_mul,hu.2,one_mul]
  have hgv' : gameValue W u v = colValue W u ⟨1,by omega⟩ := by
    rw [game_value_columns]
    calc
      _ = ∑ b, v b * colValue W u ⟨1,by omega⟩ := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : b=0
        · subst b
          rw [show v 0=0 from hz.2]
          simp
        · rw [hcols b (Nat.pos_of_ne_zero (fun hh => h (Fin.ext hh)))]
      _ = _ := by rw [← Finset.sum_mul,hv.2,one_mul]
  change saddle W u v
  refine ⟨hu, hv, ?_, ?_⟩
  · intro a
    rw [hgv]
    by_cases h : a=0
    · subst a
      exact hrow0.le
    · exact (hrows a (Nat.pos_of_ne_zero (fun hh => h (Fin.ext hh)))).le
  · intro b
    rw [hgv']
    by_cases h : b=0
    · subst b
      exact hcol0.le
    · exact (hcols b (Nat.pos_of_ne_zero (fun hh => h (Fin.ext hh)))).ge

theorem probability_equal_except {A : Type*} [Fintype A] (u v : A → ℝ)
    (hu : probabilityVector u) (hv : probabilityVector v) (k : A)
    (he : ∀ i, i ≠ k → u i = v i) : u=v := by
  classical
  have hh : ∑ i, (u i-v i) = 0 := by rw [Finset.sum_sub_distrib,hu.2,hv.2,sub_self]
  rw [Finset.sum_eq_single k (fun i _ hi => sub_eq_zero.mpr (he i hi)) (by simp)] at hh
  funext i
  by_cases hi : i=k
  · subst i
    exact sub_eq_zero.mp hh
  · exact he i hi

theorem unique_escalation_saddle (n : ℕ) (p eps α β : ℝ)
    (hp : eps < p) (hα : 0 < α) (hae : α < eps)
    (hβ : 0 < β) (ha : (n:ℝ)*α < p-eps) (hb : (n+1)*β < p-eps)
    (u' v' : Fin (n+2) → ℝ)
    (h' : saddle (finiteEscalation n p eps α β) u' v') :
    u' = dWeights n p eps β ∧ v' = rWeights n p eps α := by
  let W := finiteEscalation n p eps α β
  let u := dWeights n p eps β
  let v := rWeights n p eps α
  have h : saddle W u v := proposed_saddle n p eps α β hp hα hae hβ ha hb
  have hdiff : 0 < p-eps := sub_pos.mpr hp
  have hz := weights_zero n p eps α β
  obtain ⟨hleft,hright⟩ := saddle_cross W u u' v v' h h'
  have huPos : ∀ i, i ≠ 0 → 0 < u i := by
    intro i hi
    apply levelWeights_positive n _ _
    · exact div_pos hβ hdiff
    · rw [← mul_div_assoc,div_lt_iff₀ hdiff]; nlinarith
    · exact hi
  have hvPos : ∀ i, i ≠ 0 → 0 < v i := by
    intro i hi
    apply levelWeights_positive n _ _
    · exact div_pos hα hdiff
    · rw [← mul_div_assoc,div_lt_iff₀ hdiff]; simpa using ha
    · exact hi
  have hu0 : u' 0 = 0 := by
    by_contra hn
    have hh := saddle_supported_rows W u' v hright 0 (lt_of_le_of_ne (hright.1.1 0) (Ne.symm hn))
    have hfirst := sender_first_expected n p eps α β hp.le hae v h.2.1
    have hle := hright.2.2.1 ⟨1,by omega⟩
    change rowValue W v 0 < rowValue W v ⟨1,by omega⟩ at hfirst
    linarith
  have hv0 : v' 0 = 0 := by
    by_contra hn
    have hh := saddle_supported_cols W u v' hleft 0 (lt_of_le_of_ne (hleft.2.1.1 0) (Ne.symm hn))
    have hle := hleft.2.2.2 ⟨1,by omega⟩
    have hc := listener_adjacent_expected (n+2) 0 (by omega) p eps α β u h.1
    change colValue W u ⟨1,by omega⟩ - colValue W u 0 = _ at hc
    have h1 : u ⟨1,by omega⟩ = 1-(n:ℝ)*(β/(p-eps)) := by
      simp [u,dWeights,levelWeights]
      ring
    rw [h1] at hc
    have he : (p-eps)*(β/(p-eps))=β := by field_simp
    have hprod : (p-eps)*(1-(n:ℝ)*(β/(p-eps))) = p-eps-(n:ℝ)*β := by
      calc
        _ = p-eps-(n:ℝ)*((p-eps)*(β/(p-eps))) := by ring
        _ = _ := by rw [he]
    rw [hprod] at hc
    linarith
  constructor
  · apply probability_equal_except u' u h'.1 h.1 ⟨1,by omega⟩
    intro i hi
    by_cases h0 : i=0
    · subst i
      exact hu0.trans hz.1.symm
    · have hval0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hval1 : i.val ≠ 1 := fun h => hi (Fin.ext h)
      have hil : 1 < i.val := by omega
      let j : Fin (n+2) := ⟨i.val-1,by omega⟩
      have hj0 : j ≠ 0 := fun h => by have hj := congrArg Fin.val h; simp [j] at hj; omega
      have he1 := saddle_supported_cols W u' v hright i (hvPos i h0)
      have he2 := saddle_supported_cols W u' v hright j (hvPos j hj0)
      have hj : j.val+1=i.val := by simp [j]; omega
      have hm := listener_adjacent_expected (n+2) j.val (by rw [hj]; exact i.isLt) p eps α β u' h'.1
      have hji : (⟨j.val+1,by rw [hj]; exact i.isLt⟩ : Fin (n+2))=i := Fin.ext hj
      change colValue W u' ⟨j.val+1,by rw [hj]; exact i.isLt⟩ - colValue W u' j = _ at hm
      rw [hji,he1,he2,sub_self] at hm
      have hk : i ≠ (1 : Fin (n+2)) := fun h => by have hh := congrArg Fin.val h; simp at hh; omega
      have huval : u i = β/(p-eps) := by simp [u,dWeights,levelWeights,h0,hk]
      rw [huval,eq_div_iff hdiff.ne']
      nlinarith
  · apply probability_equal_except v' v h'.2.1 h.2.1 ⟨n+1,by omega⟩
    intro i hi
    by_cases h0 : i=0
    · subst i
      exact hv0.trans hz.2.symm
    · have hil : 0 < i.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
      have hiN : i.val ≠ n+1 := fun h => hi (Fin.ext h)
      let j : Fin (n+2) := ⟨i.val+1,by omega⟩
      have hj0 : j ≠ 0 := fun h => by have hj := congrArg Fin.val h; simp [j] at hj
      have he1 := saddle_supported_rows W u v' hleft i (huPos i h0)
      have he2 := saddle_supported_rows W u v' hleft j (huPos j hj0)
      have hm := sender_adjacent_expected (n+2) i.val hil i.isLt p eps α β v' h'.2.1
      change rowValue W v' j - rowValue W v' i = _ at hm
      rw [he1,he2,sub_self] at hm
      have hvval : v i = α/(p-eps) := by simp [v,rWeights,levelWeights,h0,hi]
      rw [hvval,eq_div_iff hdiff.ne']
      nlinarith


end
end ViramelisIV
#print axioms ViramelisIV.levelWeights_sum
#print axioms ViramelisIV.levelWeights_probability
#print axioms ViramelisIV.levelWeights_positive
#print axioms ViramelisIV.levelWeights_nonnegative
#print axioms ViramelisIV.sender_first_expected
#print axioms ViramelisIV.positive_rows_constant
#print axioms ViramelisIV.positive_cols_constant
#print axioms ViramelisIV.weights_zero
#print axioms ViramelisIV.proposed_saddle

#print axioms ViramelisIV.probability_equal_except
#print axioms ViramelisIV.unique_escalation_saddle
