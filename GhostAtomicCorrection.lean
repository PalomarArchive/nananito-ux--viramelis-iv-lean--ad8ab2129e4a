module
public import GhostAtomic

@[expose] public section

open scoped BigOperators
namespace ViramelisIV
noncomputable section
theorem ghost_kernel_correction_atomic {A : Type*} [AddCommGroup A] (N : ℕ) (hN : N≠0)
    (r v : A) (P P0 : GhostLaw A) (hP : GhostAtomic P) (hP0 : GhostAtomic P0)
    (hm : P ghostOne=1) (hm0 : P0 ghostOne=1) (hfac : P=ghostAverage N v P0) :
    ∃ C D : GhostLaw A, GhostAtomic C ∧ GhostAtomic D ∧
      C ghostOne=2/(N:ℝ) ∧ D ghostOne=2/(N:ℝ) ∧
      ghostAverage N (r+v) (P-ghostShift r P)=C-D := by
  let t:=r+v
  let C := (N:ℝ)⁻¹ • (P+ghostAverage N t (ghostShift r (ghostShift (N•v) P0)))
  let D := (N:ℝ)⁻¹ • (ghostShift (N•t) P+ghostAverage N t (ghostShift r P0))
  refine ⟨C,D,?_,?_,?_,?_,?_⟩
  · exact ghostAtomic_smul _ _ (by positivity) (ghostAtomic_add _ _ hP
      (ghostAtomic_average _ _ _ (ghostAtomic_shift _ _ (ghostAtomic_shift _ _ hP0))))
  · exact ghostAtomic_smul _ _ (by positivity) (ghostAtomic_add _ _
      (ghostAtomic_shift _ _ hP) (ghostAtomic_average _ _ _ (ghostAtomic_shift _ _ hP0)))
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

theorem ghostEliminate_correction_atomic {A : Type*} [AddCommGroup A] (N : ℕ) (hN : N≠0)
    (r : A) (vs : List A) (P : GhostLaw A) (hP : GhostAtomic P) (hm : P ghostOne=1)
    (hfactor : ∀ v∈vs, ∃ P0 : GhostLaw A, GhostAtomic P0 ∧ P0 ghostOne=1 ∧ P=ghostAverage N v P0) :
    ∃ E F : GhostLaw A, GhostAtomic E ∧ GhostAtomic F ∧
      E ghostOne=(2^(vs.length)-1:ℝ)*2/(N:ℝ) ∧ F ghostOne=(2^(vs.length)-1:ℝ)*2/(N:ℝ) ∧
      ghostEliminate N (vs.map (fun v=>r+v)) (P-ghostShift r P) = (P-ghostShift r P)+E-F := by
  induction vs with
  | nil =>
    refine ⟨0,0,ghostAtomic_zero,ghostAtomic_zero,?_,?_,?_⟩ <;> simp [ghostEliminate]
  | cons v vs ih =>
    obtain ⟨E,F,hE,hF,hEm,hFm,hEF⟩ := ih (fun v hv=>hfactor v (List.mem_cons_of_mem _ hv))
    obtain ⟨P0,hP0,hm0,hfac⟩ := hfactor v List.mem_cons_self
    obtain ⟨C,D,hC,hD,hCm,hDm,hCD⟩ := ghost_kernel_correction_atomic N hN r v P P0 hP hP0 hm hm0 hfac
    let Aop := ghostAverage N (r+v)
    refine ⟨E+Aop F+D,F+Aop E+C,
      ghostAtomic_add _ _ (ghostAtomic_add _ _ hE (ghostAtomic_average _ _ _ hF)) hD,
      ghostAtomic_add _ _ (ghostAtomic_add _ _ hF (ghostAtomic_average _ _ _ hE)) hC,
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
#print axioms ViramelisIV.ghost_kernel_correction_atomic
#print axioms ViramelisIV.ghostEliminate_correction_atomic
