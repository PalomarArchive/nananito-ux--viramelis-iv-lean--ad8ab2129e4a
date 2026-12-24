module
public import ObservableLawComplete
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

abbrev GhostLaw (A : Type*) := (A → ℝ) →ₗ[ℝ] ℝ

def ghostShift {A : Type*} [AddCommGroup A] (v : A) : GhostLaw A →ₗ[ℝ] GhostLaw A where
  toFun L :=
    { toFun := fun f => L (fun x => f (x+v))
      map_add' := by intro f g; exact L.map_add _ _
      map_smul' := by intro c f; exact L.map_smul c _ }
  map_add' := by intro L M; ext f; rfl
  map_smul' := by intro c L; ext f; rfl

def ghostAverage {A : Type*} [AddCommGroup A] (N : ℕ) (v : A) : GhostLaw A →ₗ[ℝ] GhostLaw A :=
  ((N:ℝ)⁻¹) • ∑ j ∈ Finset.range N, ghostShift (j•v)

theorem ghostShift_apply {A : Type*} [AddCommGroup A] (v : A) (L : GhostLaw A) (f : A → ℝ) :
    ghostShift v L f=L (fun x=>f (x+v)) := rfl

theorem ghostShift_zero {A : Type*} [AddCommGroup A] (L : GhostLaw A) :
    ghostShift (0:A) L=L := by
  ext f
  simp [ghostShift_apply]

theorem ghostShift_add {A : Type*} [AddCommGroup A] (u v : A) (L : GhostLaw A) :
    ghostShift (u+v) L=ghostShift u (ghostShift v L) := by
  ext f
  simp only [ghostShift_apply]
  congr 1
  funext x
  congr 1
  abel

theorem ghostShift_comm {A : Type*} [AddCommGroup A] (u v : A) (L : GhostLaw A) :
    ghostShift u (ghostShift v L)=ghostShift v (ghostShift u L) := by
  rw [← ghostShift_add,← ghostShift_add,add_comm u v]

theorem ghostAverage_apply {A : Type*} [AddCommGroup A] (N : ℕ) (v : A) (L : GhostLaw A) (f : A→ℝ) :
    ghostAverage N v L f=(N:ℝ)⁻¹*∑ j ∈ Finset.range N, ghostShift (j•v) L f := by
  simp [ghostAverage,LinearMap.sum_apply]

theorem ghostShift_average {A : Type*} [AddCommGroup A] (N : ℕ) (u v : A) (L : GhostLaw A) :
    ghostShift u (ghostAverage N v L)=ghostAverage N v (ghostShift u L) := by
  ext f
  simp only [ghostAverage_apply,ghostShift_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  funext x
  congr 1
  abel

theorem ghostAverage_comm {A : Type*} [AddCommGroup A] (N M : ℕ) (u v : A) (L : GhostLaw A) :
    ghostAverage N u (ghostAverage M v L)=ghostAverage M v (ghostAverage N u L) := by
  ext f
  simp only [ghostAverage_apply,ghostShift_apply,← Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have he : (fun x=>f ((x+i•v)+j•u))=(fun x=>f ((x+j•u)+i•v)) := by
    funext x
    congr 1
    abel
  rw [he]
  ring

theorem ghost_telescoping_sum {A : Type*} [AddCommGroup A] (N : ℕ) (v : A) (L : GhostLaw A) :
    ∑ j ∈ Finset.range N, ghostShift (j•v) L-∑ j ∈ Finset.range N, ghostShift ((j+1)•v) L =
      L-ghostShift (N•v) L := by
  induction N with
  | zero => simp [ghostShift_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    rw [show (∑ j ∈ Finset.range N, ghostShift (j•v) L)+ghostShift (N•v) L-
      ((∑ j ∈ Finset.range N, ghostShift ((j+1)•v) L)+ghostShift ((N+1)•v) L) =
      ((∑ j ∈ Finset.range N, ghostShift (j•v) L)-(∑ j ∈ Finset.range N, ghostShift ((j+1)•v) L))+
        ghostShift (N•v) L-ghostShift ((N+1)•v) L by abel]
    rw [ih]
    abel

theorem ghost_average_difference {A : Type*} [AddCommGroup A] (N : ℕ) (v : A) (L : GhostLaw A) :
    ghostAverage N v (L-ghostShift v L)=
      (N:ℝ)⁻¹ • (L-ghostShift (N•v) L) := by
  unfold ghostAverage
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,map_sub]
  rw [← smul_sub]
  congr 1
  have h : ∑ j ∈ Finset.range N, ghostShift (j•v) (ghostShift v L) =
      ∑ j ∈ Finset.range N, ghostShift ((j+1)•v) L := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [← ghostShift_add,succ_nsmul]
  rw [h,ghost_telescoping_sum]

def ghostOne {A : Type*} : A→ℝ := fun _=>1

def GhostPositive {A : Type*} (L : GhostLaw A) : Prop :=
  ∀ f : A→ℝ, (∀ x, 0≤f x) → 0≤L f

def ghostAtom {A : Type*} (x : A) : GhostLaw A where
  toFun f := f x
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem ghostAtom_positive {A : Type*} (x : A) : GhostPositive (ghostAtom x) := by
  intro f hf; exact hf x

theorem ghost_positive_zero {A : Type*} : GhostPositive (0 : GhostLaw A) := by
  intro f hf; simp

theorem ghost_positive_add {A : Type*} (L M : GhostLaw A)
    (hL : GhostPositive L) (hM : GhostPositive M) : GhostPositive (L+M) := by
  intro f hf
  exact add_nonneg (hL f hf) (hM f hf)

theorem ghost_positive_smul {A : Type*} (r : ℝ) (L : GhostLaw A)
    (hr : 0≤r) (hL : GhostPositive L) : GhostPositive (r•L) := by
  intro f hf
  exact mul_nonneg hr (hL f hf)

theorem ghost_positive_shift {A : Type*} [AddCommGroup A] (v : A) (L : GhostLaw A)
    (hL : GhostPositive L) : GhostPositive (ghostShift v L) := by
  intro f hf
  rw [ghostShift_apply]
  exact hL _ (fun x => hf (x+v))

theorem ghost_positive_average {A : Type*} [AddCommGroup A] (N : ℕ) (v : A) (L : GhostLaw A)
    (hL : GhostPositive L) : GhostPositive (ghostAverage N v L) := by
  intro f hf
  rw [ghostAverage_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => ghost_positive_shift _ _ hL f hf))

theorem ghost_shift_mass {A : Type*} [AddCommGroup A] (v : A) (L : GhostLaw A) :
    ghostShift v L ghostOne=L ghostOne := rfl

theorem ghost_average_mass {A : Type*} [AddCommGroup A] (N : ℕ) (hN : N≠0) (v : A) (L : GhostLaw A) :
    ghostAverage N v L ghostOne=L ghostOne := by
  rw [ghostAverage_apply]
  simp only [ghost_shift_mass,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have h : (N:ℝ)≠0 := by exact_mod_cast hN
  field_simp [h]

theorem ghost_positive_bound {A : Type*} (L : GhostLaw A) (hL : GhostPositive L)
    (f : A→ℝ) (hf : ∀ x, 0≤f x ∧ f x≤1) :
    0≤L f ∧ L f≤L ghostOne := by
  refine ⟨hL f (fun x=>(hf x).1),?_⟩
  have hh := hL (ghostOne-f) (fun x => sub_nonneg.mpr (hf x).2)
  rw [map_sub] at hh
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.ghostShift_apply
#print axioms ViramelisIV.ghostShift_zero
#print axioms ViramelisIV.ghostShift_add
#print axioms ViramelisIV.ghostShift_comm
#print axioms ViramelisIV.ghostAverage_apply
#print axioms ViramelisIV.ghostShift_average
#print axioms ViramelisIV.ghostAverage_comm
#print axioms ViramelisIV.ghost_telescoping_sum
#print axioms ViramelisIV.ghost_average_difference
#print axioms ViramelisIV.ghostAtom_positive
#print axioms ViramelisIV.ghost_positive_zero
#print axioms ViramelisIV.ghost_positive_add
#print axioms ViramelisIV.ghost_positive_smul
#print axioms ViramelisIV.ghost_positive_shift
#print axioms ViramelisIV.ghost_positive_average
#print axioms ViramelisIV.ghost_shift_mass
#print axioms ViramelisIV.ghost_average_mass
#print axioms ViramelisIV.ghost_positive_bound
