module
public import DemandProjection

@[expose] public section


open scoped BigOperators
set_option maxRecDepth 2048
namespace ViramelisIV
noncomputable section

def hundredU (i : Fin 100) : ℝ := 3/10+(i.val:ℝ)/1000
def hundredBeta (i : Fin 100) : ℝ := 7/10+1/2000-(i.val:ℝ)/1000

def cyclicHundred : Fin 100 ≃ Fin 100 where
  toFun i := i+1
  invFun i := i+99
  left_inv i := by
    apply Fin.ext
    simp [Fin.val_add]
    omega
  right_inv i := by
    apply Fin.ext
    simp [Fin.val_add]
    omega

def hundredVA (i : Fin 100) : ℝ := (hundredBeta i-hundredU i)/2
def hundredVB (i : Fin 100) : ℝ := (hundredBeta (cyclicHundred i)-hundredU i)/2

def hundredCurve (V : Fin 100 → ℝ) (lam z : ℝ) : ℝ :=
  (∑ i, projectedDemand (hundredU i) (V i) lam z)/100

theorem hundred_types_valid (i : Fin 100) :
    0 < hundredVA i ∧ hundredVA i < hundredU i ∧ hundredU i < 1 ∧
    0 < hundredVB i ∧ hundredVB i < hundredU i := by
  have hi : (i.val:ℝ) < 100 := by exact_mod_cast i.isLt
  have hi0 : 0 ≤ (i.val:ℝ) := by positivity
  have hj : ((cyclicHundred i).val:ℝ) < 100 := by exact_mod_cast (cyclicHundred i).isLt
  have hj0 : 0 ≤ ((cyclicHundred i).val:ℝ) := by positivity
  unfold hundredVA hundredVB hundredU hundredBeta
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem hundred_same_full_access (z : ℝ) :
    hundredCurve hundredVA 0 z = hundredCurve hundredVB 0 z := by
  simp [hundredCurve,projectedDemand]

theorem hundred_same_one_third_access (z : ℝ) :
    hundredCurve hundredVA 2 z = hundredCurve hundredVB 2 z := by
  unfold hundredCurve projectedDemand
  have ha : ∀ i, hundredU i+2*hundredVA i = hundredBeta i := by
    intro i
    unfold hundredVA
    ring
  have hb : ∀ i, hundredU i+2*hundredVB i = hundredBeta (cyclicHundred i) := by
    intro i
    unfold hundredVB
    ring
  congr 1
  calc
    _ = ∑ i : Fin 100, if hundredBeta i < z then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [ha i]
    _ = ∑ i : Fin 100, if hundredBeta (cyclicHundred i) < z then (1:ℝ) else 0 :=
      (Equiv.sum_comp cyclicHundred (fun i => if hundredBeta i < z then (1:ℝ) else 0)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [hb i]

theorem hundred_A_midpoint (i : Fin 100) :
    hundredU i+hundredVA i=2001/4000 := by
  unfold hundredVA hundredU hundredBeta
  ring

theorem cyclicHundred_val (i : Fin 100) :
    (cyclicHundred i).val = if i.val=99 then 0 else i.val+1 := by
  change (i+1).val = _
  rw [Fin.val_add]
  simp
  split <;> omega

theorem hundred_B_midpoint (i : Fin 100) :
    hundredU i+hundredVB i=if i.val=99 then (2199:ℝ)/4000 else 1999/4000 := by
  unfold hundredVB hundredU hundredBeta
  rw [cyclicHundred_val]
  split <;> push_cast <;> simp_all <;> ring

theorem hundred_A_no_buyers : hundredCurve hundredVA 1 (1/2) = 0 := by
  unfold hundredCurve projectedDemand
  simp only [one_mul,hundred_A_midpoint]
  norm_num

theorem hundred_B_ninety_nine_buyers : hundredCurve hundredVB 1 (1/2) = 99/100 := by
  unfold hundredCurve projectedDemand
  simp_rw [one_mul,hundred_B_midpoint]
  have h : (∑ i : Fin 100, if (if i.val=99 then (2199:ℝ)/4000 else 1999/4000) < 1/2 then 1 else 0)
    = ∑ i : Fin 100, ((1:ℝ) - if i = ⟨99,by decide⟩ then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i.val=99
    · have h' : i=⟨99,by decide⟩ := Fin.ext h
      simp [h']
      norm_num
    · have h' : i ≠ (99 : Fin 100) := fun hh => h (congrArg Fin.val hh)
      simp [h,h']
      norm_num
  rw [h,Finset.sum_sub_distrib]
  norm_num

theorem hundred_omitted_direction_gap :
    (∀ z, hundredCurve hundredVA 0 z = hundredCurve hundredVB 0 z) ∧
    (∀ z, hundredCurve hundredVA 2 z = hundredCurve hundredVB 2 z) ∧
    hundredCurve hundredVB 1 (1/2)-hundredCurve hundredVA 1 (1/2)=99/100 := by
  exact ⟨hundred_same_full_access,hundred_same_one_third_access,
    by rw [hundred_A_no_buyers,hundred_B_ninety_nine_buyers,sub_zero]⟩

end
end ViramelisIV
#print axioms ViramelisIV.hundred_types_valid
#print axioms ViramelisIV.hundred_same_full_access
#print axioms ViramelisIV.hundred_same_one_third_access
#print axioms ViramelisIV.hundred_A_midpoint
#print axioms ViramelisIV.cyclicHundred_val
#print axioms ViramelisIV.hundred_B_midpoint
#print axioms ViramelisIV.hundred_A_no_buyers
#print axioms ViramelisIV.hundred_B_ninety_nine_buyers
#print axioms ViramelisIV.hundred_omitted_direction_gap
