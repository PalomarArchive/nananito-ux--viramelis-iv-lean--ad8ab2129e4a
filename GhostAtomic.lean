module
public import GhostConstruction

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

def GhostAtomic {A : Type*} (L : GhostLaw A) : Prop :=
  ∃ l : List (ℝ×A), (∀ e∈l, 0≤e.1) ∧ ∀ f : A→ℝ, L f=(l.map (fun e=>e.1*f e.2)).sum

theorem ghostAtomic_atom {A : Type*} (x : A) : GhostAtomic (ghostAtom x) := by
  refine ⟨[(1,x)],?_,?_⟩
  · intro e he
    simp at he
    subst e
    norm_num
  · intro f
    simp [ghostAtom]

theorem ghostAtomic_zero {A : Type*} : GhostAtomic (0 : GhostLaw A) := by
  exact ⟨[],by simp,by simp⟩

theorem ghostAtomic_add {A : Type*} (L M : GhostLaw A) (hL : GhostAtomic L) (hM : GhostAtomic M) :
    GhostAtomic (L+M) := by
  obtain ⟨l,hl,hLe⟩ := hL
  obtain ⟨m,hm,hMe⟩ := hM
  refine ⟨l++m,?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with h|h
    · exact hl e h
    · exact hm e h
  · intro f
    simp only [LinearMap.add_apply,List.map_append,List.sum_append,hLe f,hMe f]

theorem ghostAtomic_smul {A : Type*} (r : ℝ) (L : GhostLaw A) (hr : 0≤r) (hL : GhostAtomic L) :
    GhostAtomic (r•L) := by
  obtain ⟨l,hl,hLe⟩ := hL
  refine ⟨l.map (fun e=>(r*e.1,e.2)),?_,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact mul_nonneg hr (hl x hx)
  · intro f
    simp only [LinearMap.smul_apply,smul_eq_mul,hLe f,List.map_map]
    change r*(l.map (fun e=>e.1*f e.2)).sum=(l.map (fun e=>r*e.1*f e.2)).sum
    clear hLe hl
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [mul_add,ih]
      ring

theorem ghostAtomic_shift {A : Type*} [AddCommGroup A] (v : A) (L : GhostLaw A) (hL : GhostAtomic L) :
    GhostAtomic (ghostShift v L) := by
  obtain ⟨l,hl,hLe⟩ := hL
  refine ⟨l.map (fun e=>(e.1,e.2+v)),?_,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact hl x hx
  · intro f
    rw [ghostShift_apply,hLe]
    rw [List.map_map]
    rfl

theorem ghostAtomic_sum {A I : Type*} (s : Finset I) (L : I→GhostLaw A)
    (hL : ∀ i∈s, GhostAtomic (L i)) : GhostAtomic (∑ i∈s,L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ghostAtomic_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ghostAtomic_add _ _ (hL i (Finset.mem_insert_self _ _))
      (ih (fun j hj=>hL j (Finset.mem_insert_of_mem hj)))

theorem ghostAtomic_average {A : Type*} [AddCommGroup A] (N : ℕ) (v : A) (L : GhostLaw A)
    (hL : GhostAtomic L) : GhostAtomic (ghostAverage N v L) := by
  unfold ghostAverage
  simp only [LinearMap.smul_apply,LinearMap.sum_apply]
  exact ghostAtomic_smul _ _ (by positivity) (ghostAtomic_sum _ _ (fun j _=>ghostAtomic_shift (j•v) L hL))

theorem ghostAtomic_positive {A : Type*} (L : GhostLaw A) (hL : GhostAtomic L) : GhostPositive L := by
  obtain ⟨l,hl,hLe⟩ := hL
  intro f hf
  rw [hLe]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (hl e he) (hf e.2)

theorem ghostFold_atomic {A : Type*} [AddCommGroup A] (N : ℕ) (vs : List A) (L : GhostLaw A)
    (hL : GhostAtomic L) : GhostAtomic (ghostFold N vs L) := by
  induction vs with
  | nil => exact hL
  | cons v vs ih => exact ghostAtomic_average N v _ ih

theorem ghostFold_factor_atomic {A : Type*} [AddCommGroup A] (N : ℕ) (hN : N≠0)
    (vs : List A) (v : A) (hv : v∈vs) (L : GhostLaw A) (hL : GhostAtomic L) :
    ∃ L0 : GhostLaw A, GhostAtomic L0 ∧ L0 ghostOne=L ghostOne ∧
      ghostFold N vs L=ghostAverage N v L0 := by
  induction vs with
  | nil => simp at hv
  | cons a vs ih =>
    rcases List.mem_cons.mp hv with h | h
    · subst a
      exact ⟨ghostFold N vs L,ghostFold_atomic N vs L hL,
        (ghostFold_positive_mass N hN vs L (ghostAtomic_positive L hL)).2,rfl⟩
    · obtain ⟨L0,hp,hm,he⟩ := ih h
      refine ⟨ghostAverage N a L0,ghostAtomic_average N a L0 hp,
        (ghost_average_mass N hN a L0).trans hm,?_⟩
      change ghostAverage N a (ghostFold N vs L) = _
      rw [he,ghostAverage_comm]

end
end ViramelisIV
#print axioms ViramelisIV.ghostAtomic_atom
#print axioms ViramelisIV.ghostAtomic_zero
#print axioms ViramelisIV.ghostAtomic_add
#print axioms ViramelisIV.ghostAtomic_smul
#print axioms ViramelisIV.ghostAtomic_shift
#print axioms ViramelisIV.ghostAtomic_sum
#print axioms ViramelisIV.ghostAtomic_average
#print axioms ViramelisIV.ghostAtomic_positive
#print axioms ViramelisIV.ghostFold_atomic
#print axioms ViramelisIV.ghostFold_factor_atomic
