module
public import GhostOperators

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

def ghostFold {A : Type*} [AddCommGroup A] (N : ℕ) : List A→GhostLaw A→GhostLaw A
  | [], L => L
  | v::vs,L => ghostAverage N v (ghostFold N vs L)

def ghostEliminate {A : Type*} [AddCommGroup A] (N : ℕ) : List A→GhostLaw A→GhostLaw A
  | [],L => L
  | v::vs,L => ghostEliminate N vs L-ghostAverage N v (ghostEliminate N vs L)

theorem ghostFold_positive_mass {A : Type*} [AddCommGroup A] (N : ℕ) (hN : N≠0)
    (vs : List A) (L : GhostLaw A) (hL : GhostPositive L) :
    GhostPositive (ghostFold N vs L) ∧ ghostFold N vs L ghostOne=L ghostOne := by
  induction vs with
  | nil => exact ⟨hL,rfl⟩
  | cons v vs ih =>
    change GhostPositive (ghostAverage N v (ghostFold N vs L)) ∧ ghostAverage N v (ghostFold N vs L) ghostOne=L ghostOne
    exact ⟨ghost_positive_average N v _ ih.1,(ghost_average_mass N hN v _).trans ih.2⟩

theorem ghostFold_factor {A : Type*} [AddCommGroup A] (N : ℕ) (hN : N≠0)
    (vs : List A) (v : A) (hv : v∈vs) (L : GhostLaw A) (hL : GhostPositive L) :
    ∃ L0 : GhostLaw A, GhostPositive L0 ∧ L0 ghostOne=L ghostOne ∧
      ghostFold N vs L=ghostAverage N v L0 := by
  induction vs with
  | nil => simp at hv
  | cons a vs ih =>
    rcases List.mem_cons.mp hv with h | h
    · subst a
      exact ⟨ghostFold N vs L,(ghostFold_positive_mass N hN vs L hL).1,
        (ghostFold_positive_mass N hN vs L hL).2,rfl⟩
    · obtain ⟨L0,hp,hm,he⟩ := ih h
      refine ⟨ghostAverage N a L0,ghost_positive_average N a L0 hp,
        (ghost_average_mass N hN a L0).trans hm,?_⟩
      change ghostAverage N a (ghostFold N vs L) = _
      rw [he,ghostAverage_comm]

def GhostInvariant {A : Type*} [AddCommGroup A] (v : A) (f : A→ℝ) : Prop :=
  ∀ x, f (x+v)=f x

theorem ghostInvariant_nsmul {A : Type*} [AddCommGroup A] (v : A) (f : A→ℝ)
    (hf : GhostInvariant v f) (n : ℕ) (x : A) :
    f (x+n•v)=f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,← add_assoc,hf,ih]

theorem ghostAverage_invariant {A : Type*} [AddCommGroup A] (N : ℕ) (hN : N≠0)
    (v : A) (L : GhostLaw A) (f : A→ℝ) (hf : GhostInvariant v f) :
    ghostAverage N v L f=L f := by
  rw [ghostAverage_apply]
  have h : ∀ j : ℕ, ghostShift (j•v) L f=L f := by
    intro j
    rw [ghostShift_apply]
    have he : (fun x=>f (x+j•v))=f := funext (ghostInvariant_nsmul v f hf j)
    rw [he]
  simp_rw [h]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have h0 : (N:ℝ)≠0 := by exact_mod_cast hN
  field_simp [h0]

theorem ghostEliminate_invariant {A : Type*} [AddCommGroup A] (N : ℕ) (hN : N≠0)
    (vs : List A) (v : A) (hv : v∈vs) (L : GhostLaw A) (f : A→ℝ)
    (hf : GhostInvariant v f) : ghostEliminate N vs L f=0 := by
  induction vs generalizing f with
  | nil => simp at hv
  | cons a vs ih =>
    rcases List.mem_cons.mp hv with h | h
    · subst a
      change ghostEliminate N vs L f-ghostAverage N v (ghostEliminate N vs L) f=0
      rw [ghostAverage_invariant N hN v _ f hf,sub_self]
    · change ghostEliminate N vs L f-ghostAverage N a (ghostEliminate N vs L) f=0
      rw [ih h f hf,ghostAverage_apply]
      simp only [ghostShift_apply]
      have hShift : ∀ j : ℕ, GhostInvariant v (fun x=>f (x+j•a)) := by
        intro j x
        change f (x+v+j•a)=f (x+j•a)
        rw [show x+v+j•a=x+j•a+v by abel,hf]
      simp_rw [fun j => ih h (fun x=>f (x+j•a)) (hShift j)]
      simp

theorem ghost_kernel_correction {A : Type*} [AddCommGroup A] (N : ℕ) (hN : N≠0)
    (r v : A) (P P0 : GhostLaw A) (hP : GhostPositive P) (hP0 : GhostPositive P0)
    (hm : P ghostOne=1) (hm0 : P0 ghostOne=1) (hfac : P=ghostAverage N v P0) :
    ∃ C D : GhostLaw A, GhostPositive C ∧ GhostPositive D ∧
      C ghostOne=2/(N:ℝ) ∧ D ghostOne=2/(N:ℝ) ∧
      ghostAverage N (r+v) (P-ghostShift r P)=C-D := by
  let t:=r+v
  let C := (N:ℝ)⁻¹ • (P+ghostAverage N t (ghostShift r (ghostShift (N•v) P0)))
  let D := (N:ℝ)⁻¹ • (ghostShift (N•t) P+ghostAverage N t (ghostShift r P0))
  refine ⟨C,D,?_,?_,?_,?_,?_⟩
  · exact ghost_positive_smul _ _ (by positivity) (ghost_positive_add _ _ hP
      (ghost_positive_average _ _ _ (ghost_positive_shift _ _ (ghost_positive_shift _ _ hP0))))
  · exact ghost_positive_smul _ _ (by positivity) (ghost_positive_add _ _
      (ghost_positive_shift _ _ hP) (ghost_positive_average _ _ _ (ghost_positive_shift _ _ hP0)))
  · change (N:ℝ)⁻¹*(P ghostOne+ghostAverage N t (ghostShift r (ghostShift (N•v) P0)) ghostOne)=_
    rw [ghost_average_mass N hN,ghost_shift_mass,ghost_shift_mass,hm,hm0]
    ring
  · change (N:ℝ)⁻¹*(ghostShift (N•t) P ghostOne+ghostAverage N t (ghostShift r P0) ghostOne)=_
    rw [ghost_shift_mass,ghost_average_mass N hN,ghost_shift_mass,hm,hm0]
    ring
  · have htel : ghostAverage N t (P-ghostShift t P)=(N:ℝ)⁻¹ • (P-ghostShift (N•t) P) :=
      ghost_average_difference N t P
    have hV : ghostShift v P-P = (N:ℝ)⁻¹ • (ghostShift (N•v) P0-P0) := by
      rw [hfac,ghostShift_average,← neg_sub (ghostAverage N v P0),← map_sub,ghost_average_difference]
      simp only [smul_sub]
      abel
    have heq : P-ghostShift r P=(P-ghostShift t P)+ghostShift r (ghostShift v P-P) := by
      rw [map_sub,← ghostShift_add r v P]
      abel
    rw [heq,map_add,htel,hV,map_smul,map_smul,map_sub,map_sub]
    dsimp [C,D,t] at *
    simp only [smul_sub,smul_add]
    abel

theorem ghostEliminate_correction {A : Type*} [AddCommGroup A] (N : ℕ) (hN : N≠0)
    (r : A) (vs : List A) (P : GhostLaw A) (hP : GhostPositive P) (hm : P ghostOne=1)
    (hfactor : ∀ v∈vs, ∃ P0 : GhostLaw A, GhostPositive P0 ∧ P0 ghostOne=1 ∧ P=ghostAverage N v P0) :
    ∃ E F : GhostLaw A, GhostPositive E ∧ GhostPositive F ∧
      E ghostOne=(2^(vs.length)-1:ℝ)*2/(N:ℝ) ∧ F ghostOne=(2^(vs.length)-1:ℝ)*2/(N:ℝ) ∧
      ghostEliminate N (vs.map (fun v=>r+v)) (P-ghostShift r P) = (P-ghostShift r P)+E-F := by
  induction vs with
  | nil =>
    refine ⟨0,0,ghost_positive_zero,ghost_positive_zero,?_,?_,?_⟩ <;> simp [ghostEliminate]
  | cons v vs ih =>
    obtain ⟨E,F,hE,hF,hEm,hFm,hEF⟩ := ih (fun v hv=>hfactor v (List.mem_cons_of_mem _ hv))
    obtain ⟨P0,hP0,hm0,hfac⟩ := hfactor v List.mem_cons_self
    obtain ⟨C,D,hC,hD,hCm,hDm,hCD⟩ := ghost_kernel_correction N hN r v P P0 hP hP0 hm hm0 hfac
    let Aop := ghostAverage N (r+v)
    refine ⟨E+Aop F+D,F+Aop E+C,
      ghost_positive_add _ _ (ghost_positive_add _ _ hE (ghost_positive_average _ _ _ hF)) hD,
      ghost_positive_add _ _ (ghost_positive_add _ _ hF (ghost_positive_average _ _ _ hE)) hC,
      ?_,?_,?_⟩
    · change E ghostOne+Aop F ghostOne+D ghostOne=_
      rw [show Aop F ghostOne=F ghostOne from ghost_average_mass N hN _ _,hEm,hFm,hDm]
      simp [List.length_cons,pow_succ]
      ring
    · change F ghostOne+Aop E ghostOne+C ghostOne=_
      rw [show Aop E ghostOne=E ghostOne from ghost_average_mass N hN _ _,hFm,hEm,hCm]
      simp [List.length_cons,pow_succ]
      ring
    · change ghostEliminate N (vs.map (fun v=>r+v)) (P-ghostShift r P)-
        ghostAverage N (r+v) (ghostEliminate N (vs.map (fun v=>r+v)) (P-ghostShift r P))=_
      rw [hEF,map_sub,map_add,hCD]
      dsimp [Aop]
      abel

end
end ViramelisIV
#print axioms ViramelisIV.ghostFold_positive_mass
#print axioms ViramelisIV.ghostFold_factor
#print axioms ViramelisIV.ghostInvariant_nsmul
#print axioms ViramelisIV.ghostAverage_invariant
#print axioms ViramelisIV.ghostEliminate_invariant
#print axioms ViramelisIV.ghost_kernel_correction
#print axioms ViramelisIV.ghostEliminate_correction
