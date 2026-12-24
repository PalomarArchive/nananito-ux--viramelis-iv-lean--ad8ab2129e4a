module
public import GhostAtomicCorrection

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

abbrev GhostPlane := ℝ×ℝ

def ghostHorizontal : GhostPlane := (1,0)
def ghostVertical (b : ℝ) : GhostPlane := (0,-1/b)
def ghostProjection (b : ℝ) (x : GhostPlane) := x.1+b*x.2
def ghostThreshold (b z : ℝ) (x : GhostPlane) : ℝ := if ghostProjection b x<z then 1 else 0
def ghostBase (N : ℕ) (bs : List ℝ) : GhostLaw GhostPlane :=
  ghostFold N (bs.map ghostVertical) (ghostAtom (-1/2,0))

theorem ghostBase_atomic (N : ℕ) (bs : List ℝ) : GhostAtomic (ghostBase N bs) :=
  ghostFold_atomic N _ _ (ghostAtomic_atom _)

theorem ghostBase_mass (N : ℕ) (hN : N≠0) (bs : List ℝ) : ghostBase N bs ghostOne=1 := by
  exact (ghostFold_positive_mass N hN _ _ (ghostAtom_positive _)).2

theorem ghostFold_vertical (N : ℕ) (hN : N≠0) (bs : List ℝ) (L : GhostLaw GhostPlane)
    (f : GhostPlane→ℝ) (hf : ∀ x y : GhostPlane, x.1=y.1 → f x=f y) :
    ghostFold N (bs.map ghostVertical) L f=L f := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change ghostAverage N (ghostVertical b) (ghostFold N (bs.map ghostVertical) L) f=L f
    rw [ghostAverage_invariant N hN _ _ _ (fun x=>hf _ _ (by simp [ghostVertical]))]
    exact ih

theorem ghostBase_threshold (N : ℕ) (hN : N≠0) (bs : List ℝ) :
    ghostBase N bs (ghostThreshold 0 0)=1 ∧
    ghostShift ghostHorizontal (ghostBase N bs) (ghostThreshold 0 0)=0 := by
  constructor
  · unfold ghostBase
    rw [ghostFold_vertical N hN bs _ _ (fun x y h=>by simp [ghostThreshold,ghostProjection,h])]
    norm_num [ghostAtom,ghostThreshold,ghostProjection]
  · rw [ghostShift_apply]
    unfold ghostBase
    rw [ghostFold_vertical N hN bs _ _ (fun x y h=>by simp [ghostThreshold,ghostProjection,ghostHorizontal,h])]
    norm_num [ghostAtom,ghostThreshold,ghostProjection,ghostHorizontal]

theorem ghostProjection_invariant (b : ℝ) (hb : b≠0) (f : ℝ→ℝ) :
    GhostInvariant (ghostHorizontal+ghostVertical b) (fun x=>f (ghostProjection b x)) := by
  intro x
  change f (ghostProjection b (x+(ghostHorizontal+ghostVertical b)))=f (ghostProjection b x)
  congr 1
  unfold ghostProjection ghostHorizontal ghostVertical
  simp only [Prod.fst_add,Prod.snd_add,add_zero,zero_add]
  field_simp [hb]
  ring

theorem ghostPair_general {A : Type*} [AddCommGroup A] (N : ℕ) (hN : N≠0)
    (r : A) (vs : List A) (P : GhostLaw A) (hP : GhostAtomic P) (hm : P ghostOne=1)
    (hfactor : ∀ v∈vs, ∃ P0 : GhostLaw A, GhostAtomic P0 ∧ P0 ghostOne=1 ∧ P=ghostAverage N v P0) :
    ∃ L M : GhostLaw A, GhostAtomic L ∧ GhostAtomic M ∧ L ghostOne=1 ∧ M ghostOne=1 ∧
      (∀ v∈vs, ∀ f : A→ℝ, GhostInvariant (r+v) f → L f=M f) ∧
      (∀ f : A→ℝ, (∀ x,0≤f x ∧ f x≤1) → P f=1 → ghostShift r P f=0 →
        (1-(2^vs.length-1:ℝ)*2/(N:ℝ))/(1+(2^vs.length-1:ℝ)*2/(N:ℝ)) ≤ L f-M f) := by
  obtain ⟨E,F,hE,hF,hEm,hFm,hEF⟩ := ghostEliminate_correction_atomic N hN r vs P hP hm hfactor
  let e : ℝ := (2^vs.length-1:ℝ)*2/(N:ℝ)
  have he : 0≤e := by
    unfold e
    have hh : (1:ℝ)≤2^vs.length := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
    positivity
  have he1 : 0<1+e := by linarith
  let L := (1+e)⁻¹ • (P+E)
  let M := (1+e)⁻¹ • (ghostShift r P+F)
  have hL : GhostAtomic L := ghostAtomic_smul _ _ (by positivity) (ghostAtomic_add _ _ hP hE)
  have hM : GhostAtomic M := ghostAtomic_smul _ _ (by positivity)
    (ghostAtomic_add _ _ (ghostAtomic_shift r P hP) hF)
  refine ⟨L,M,hL,hM,?_,?_,?_,?_⟩
  · change (1+e)⁻¹*(P ghostOne+E ghostOne)=1
    rw [hm,show E ghostOne=e from hEm,inv_mul_cancel₀ he1.ne']
  · change (1+e)⁻¹*(ghostShift r P ghostOne+F ghostOne)=1
    rw [ghost_shift_mass,hm,show F ghostOne=e from hFm,inv_mul_cancel₀ he1.ne']
  · intro v hv f hf
    have h := ghostEliminate_invariant N hN (vs.map (fun v=>r+v)) (r+v) (List.mem_map.mpr ⟨v,hv,rfl⟩) (P-ghostShift r P) f hf
    rw [hEF] at h
    change P f-ghostShift r P f+E f-F f=0 at h
    change (1+e)⁻¹*(P f+E f)=(1+e)⁻¹*(ghostShift r P f+F f)
    congr 1
    linarith
  · intro f hf hp hq
    have h1 := ghost_positive_bound E (ghostAtomic_positive E hE) f hf
    have h2 := ghost_positive_bound F (ghostAtomic_positive F hF) f hf
    change (1-e)/(1+e)≤(1+e)⁻¹*(P f+E f)-(1+e)⁻¹*(ghostShift r P f+F f)
    rw [hp,hq,zero_add]
    have hFm' : F ghostOne=e := hFm
    have hh : 1-e≤1+E f-F f := by linarith [h1.1,h2.2]
    have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr he1.le)
    rw [show (1-e)/(1+e)=(1+e)⁻¹*(1-e) by ring]
    linarith

theorem finite_omitted_direction_gap_abstract (N : ℕ) (hN : N≠0) (bs : List ℝ) (hb : ∀ b∈bs, b≠0) :
    ∃ L M : GhostLaw GhostPlane, GhostAtomic L ∧ GhostAtomic M ∧ L ghostOne=1 ∧ M ghostOne=1 ∧
      (∀ b∈bs, ∀ f : ℝ→ℝ, L (fun x=>f (ghostProjection b x))=M (fun x=>f (ghostProjection b x))) ∧
      (1-(2^bs.length-1:ℝ)*2/(N:ℝ))/(1+(2^bs.length-1:ℝ)*2/(N:ℝ))≤
        L (ghostThreshold 0 0)-M (ghostThreshold 0 0) := by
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
  · have hh := ghostBase_threshold N hN bs
    have hbound : ∀ x, 0≤ghostThreshold 0 0 x ∧ ghostThreshold 0 0 x≤1 := by
      intro x
      unfold ghostThreshold
      split <;> norm_num
    simpa using hGap (ghostThreshold 0 0) hbound hh.1 hh.2

end
end ViramelisIV
#print axioms ViramelisIV.ghostBase_atomic
#print axioms ViramelisIV.ghostBase_mass
#print axioms ViramelisIV.ghostFold_vertical
#print axioms ViramelisIV.ghostBase_threshold
#print axioms ViramelisIV.ghostProjection_invariant
#print axioms ViramelisIV.ghostPair_general
#print axioms ViramelisIV.finite_omitted_direction_gap_abstract
