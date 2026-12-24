module
public import GhostPair

@[expose] public section


namespace ViramelisIV
noncomputable section

theorem finite_omitted_direction_all_tests (N : ℕ) (hN : N≠0) (bs : List ℝ) (hb : ∀ b∈bs, b≠0) :
    ∃ L M : GhostLaw GhostPlane, GhostAtomic L ∧ GhostAtomic M ∧ L ghostOne=1 ∧ M ghostOne=1 ∧
      (∀ b∈bs, ∀ f : ℝ→ℝ, L (fun x=>f (ghostProjection b x))=M (fun x=>f (ghostProjection b x))) ∧
      (∀ g : ℝ→ℝ, (∀ x,0≤g x ∧ g x≤1) → g (-1/2)=1 → g (1/2)=0 →
        (1-(2^bs.length-1:ℝ)*2/(N:ℝ))/(1+(2^bs.length-1:ℝ)*2/(N:ℝ))≤
        L (fun x=>g x.1)-M (fun x=>g x.1)) := by
  let P := ghostBase N bs
  have hP := ghostBase_atomic N bs
  have hm := ghostBase_mass N hN bs
  have hfactor : ∀ v∈bs.map ghostVertical, ∃ P0 : GhostLaw GhostPlane, GhostAtomic P0 ∧
      P0 ghostOne=1 ∧ P=ghostAverage N v P0 := by
    intro v hv
    obtain ⟨P0,hP0,hm0,hfac⟩ := ghostFold_factor_atomic N hN _ v hv (ghostAtom (-1/2,0)) (ghostAtomic_atom _)
    exact ⟨P0,hP0,hm0,hfac⟩
  obtain ⟨L,M,hL,hM,hLm,hMm,hProj,hGap⟩ := ghostPair_general N hN ghostHorizontal (bs.map ghostVertical) P hP hm hfactor
  refine ⟨L,M,hL,hM,hLm,hMm,?_,?_⟩
  · intro b h f
    exact hProj (ghostVertical b) (List.mem_map.mpr ⟨b,h,rfl⟩) _ (ghostProjection_invariant b (hb b h) f)
  · intro g hg hneg hpos
    have h1 : P (fun x=>g x.1)=1 := by
      unfold P ghostBase
      rw [ghostFold_vertical N hN bs _ _ (fun x y h=>congrArg g h)]
      exact hneg
    have h2 : ghostShift ghostHorizontal P (fun x=>g x.1)=0 := by
      rw [ghostShift_apply]
      unfold P ghostBase
      rw [ghostFold_vertical N hN bs _ _ (fun x y h=>by simp [ghostHorizontal,h])]
      change g ((-1/2:ℝ)+1)=0
      convert hpos using 1
      norm_num
    simpa using hGap (fun x=>g x.1) (fun x=>hg x.1) h1 h2

theorem ghost_gap_approaches_one (K : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, N≠0 ∧ 1-ε < (1-(2^K-1:ℝ)*2/(N:ℝ))/(1+(2^K-1:ℝ)*2/(N:ℝ)) := by
  let C : ℝ := (2^K-1)*2
  have hC : 0≤C := by
    unfold C
    have hh : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
    positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C/ε+1)
  have hNp : 0<(N:ℝ) := by
    have hh := div_nonneg (by positivity : 0≤2*C) hε.le
    linarith
  have hN0 : N≠0 := by exact_mod_cast hNp.ne'
  refine ⟨N,hN0,?_⟩
  change 1-ε < (1-C/(N:ℝ))/(1+C/(N:ℝ))
  have he : 0≤C/(N:ℝ) := div_nonneg hC hNp.le
  have hsmall : 2*(C/(N:ℝ))<ε := by
    have hh : 2*C/ε < (N:ℝ) := by linarith
    have hh' := (div_lt_iff₀ hε).mp hh
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hNp).mpr (by nlinarith)
  rw [lt_div_iff₀ (by linarith : 0<1+C/(N:ℝ))]
  nlinarith [mul_nonneg hε.le he]

theorem finite_omitted_direction_arbitrary_gap (bs : List ℝ) (hb : ∀ b∈bs, b≠0) (ε : ℝ) (hε : 0<ε) :
    ∃ L M : GhostLaw GhostPlane, GhostAtomic L ∧ GhostAtomic M ∧ L ghostOne=1 ∧ M ghostOne=1 ∧
      (∀ b∈bs, ∀ f : ℝ→ℝ, L (fun x=>f (ghostProjection b x))=M (fun x=>f (ghostProjection b x))) ∧
      (∀ g : ℝ→ℝ, (∀ x,0≤g x ∧ g x≤1) → g (-1/2)=1 → g (1/2)=0 →
        1-ε < L (fun x=>g x.1)-M (fun x=>g x.1)) := by
  obtain ⟨N,hN,hGap⟩ := ghost_gap_approaches_one bs.length ε hε
  obtain ⟨L,M,hL,hM,hm1,hm2,hproj,hgap⟩ := finite_omitted_direction_all_tests N hN bs hb
  exact ⟨L,M,hL,hM,hm1,hm2,hproj,fun g hg h1 h2=>lt_of_lt_of_le hGap (hgap g hg h1 h2)⟩

end
end ViramelisIV
#print axioms ViramelisIV.finite_omitted_direction_all_tests
#print axioms ViramelisIV.ghost_gap_approaches_one
#print axioms ViramelisIV.finite_omitted_direction_arbitrary_gap
