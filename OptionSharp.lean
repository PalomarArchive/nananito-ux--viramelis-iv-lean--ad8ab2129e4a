module
public import OptionMixtures

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

def twoCostMass (w : ℝ) (i : Bool) : ℝ := if i then w else 1/2-w
def twoCostEffort (i : Bool) : ℝ := if i then 0 else 2

theorem two_cost_mass (w : ℝ) : ∑ i, twoCostMass w i = 1/2 := by
  rw [Fintype.sum_bool]
  simp [twoCostMass]

theorem two_cost_nonnegative (w : ℝ) (hw : 0≤w ∧ w≤1/2) (i : Bool) :
    0≤twoCostMass w i := by
  cases i <;> simp [twoCostMass] <;> linarith [hw.1,hw.2]

theorem two_cost_restricted_perfect (w : ℝ) :
    ∑ i, twoCostMass w i * effortDemand (7/16) (twoCostEffort i)=w*(7/16) := by
  rw [Fintype.sum_bool]
  norm_num [twoCostMass,twoCostEffort,effortDemand,max_def]

theorem two_cost_restricted_imperfect (w : ℝ) :
    ∑ i, twoCostMass w i * effortDemand (19/80) (twoCostEffort i)=w*(19/80) := by
  rw [Fintype.sum_bool]
  norm_num [twoCostMass,twoCostEffort,effortDemand,max_def]

theorem two_cost_restored_perfect (w : ℝ) :
    ∑ i, twoCostMass w i * restoredDemand (7/16) (twoCostEffort i)=w := by
  rw [Fintype.sum_bool]
  norm_num [twoCostMass,twoCostEffort,restoredDemand,max_def,min_def]

theorem two_cost_restored_imperfect (w : ℝ) :
    ∑ i, twoCostMass w i * restoredDemand (19/80) (twoCostEffort i)=w*(19/20) := by
  rw [Fintype.sum_bool]
  norm_num [twoCostMass,twoCostEffort,restoredDemand,max_def,min_def]

theorem sharp_restoration_population (d : ℝ) (hd : 0≤d ∧ d≤27/80) :
    ∃ (w1 w2 : Bool → ℝ) (s : Bool → ℝ),
      (∀ i, 0≤w1 i ∧ 0≤w2 i ∧ 0≤s i) ∧
      (∑ i,w1 i)=1/2 ∧ (∑ i,w2 i)=1/2 ∧
      (∑ i,w1 i*effortDemand (7/16) (s i))+
        (∑ i,w2 i*effortDemand (19/80) (s i))=d ∧
      (∑ i,w1 i*restoredDemand (7/16) (s i))+
        (∑ i,w2 i*restoredDemand (19/80) (s i))=restorationBound d := by
  obtain ⟨w1,w2,h1,h2,h3,h4,hd',he⟩ := envelope_attainment_masses d hd
  refine ⟨twoCostMass w1,twoCostMass w2,twoCostEffort,?_,two_cost_mass w1,two_cost_mass w2,?_,?_⟩
  · intro i
    exact ⟨two_cost_nonnegative w1 ⟨h1,h2⟩ i,two_cost_nonnegative w2 ⟨h3,h4⟩ i,by cases i <;> norm_num [twoCostEffort]⟩
  · rw [two_cost_restricted_perfect,two_cost_restricted_imperfect,hd']
  · rw [two_cost_restored_perfect,two_cost_restored_imperfect,he]

theorem finite_grid_global {I J : Type*} [Fintype I] [Fintype J]
    (w a c : I → ℝ) (hw : probabilityVector w) (ha : ∀ i, 0≤a i)
    (grid : J → ℝ) (H M : ℝ)
    (hgrid : ∀ j, finiteOptionValue w (fun i => (1+a i)/2) (fun i => (1-a i)^2/8-c i) (grid j)≤M)
    (hmid : ∃ j, grid j=1/2)
    (hcover : ∀ m : ℝ, 1/2≤m → m≤1 → ∃ j k, grid j≤m ∧ m≤grid k ∧ grid j<grid k ∧ grid k-grid j≤H) :
    ∀ m : ℝ, 0≤m → m≤1 →
      finiteOptionValue w (fun i => (1+a i)/2) (fun i => (1-a i)^2/8-c i) m ≤ M+H^2/8 := by
  intro m hm hm1
  by_cases hh : m≤1/2
  · obtain ⟨j,hj⟩ := hmid
    have hle : finiteOptionValue w (fun i => (1+a i)/2) (fun i => (1-a i)^2/8-c i) m ≤
        finiteOptionValue w (fun i => (1+a i)/2) (fun i => (1-a i)^2/8-c i) (1/2) := by
      unfold finiteOptionValue
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (linked_option_monotone_left (a i) (c i) m (1/2) (ha i) hm hh (by norm_num)) (hw.1 i))
    have hg := hgrid j
    rw [hj] at hg
    nlinarith [sq_nonneg H]
  · obtain ⟨j,k,hj,hk,hjk,hH⟩ := hcover m (le_of_not_ge hh) hm1
    exact finite_grid_peak_bound w _ _ hw _ _ _ _ _ hj hk hjk hH (hgrid j) (hgrid k)

end
end ViramelisIV
#print axioms ViramelisIV.two_cost_mass
#print axioms ViramelisIV.two_cost_nonnegative
#print axioms ViramelisIV.two_cost_restricted_perfect
#print axioms ViramelisIV.two_cost_restricted_imperfect
#print axioms ViramelisIV.two_cost_restored_perfect
#print axioms ViramelisIV.two_cost_restored_imperfect
#print axioms ViramelisIV.sharp_restoration_population
#print axioms ViramelisIV.finite_grid_global
