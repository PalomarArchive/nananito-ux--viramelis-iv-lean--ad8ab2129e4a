module
public import DecisionFinite

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

def effortDemand (g s : ℝ) : ℝ := max 0 (g-s)
def restoredDemand (g s : ℝ) : ℝ := min 1 (max 0 (4*g-s))
def restorationBound (d : ℝ) : ℝ := max ((16/7)*d) (4*d-3/8)

theorem demand_range (g s : ℝ) (hg : 0 ≤ g) (hs : 0 ≤ s) :
    0 ≤ effortDemand g s ∧ effortDemand g s ≤ g := by
  unfold effortDemand
  exact ⟨le_max_left _ _, max_le hg (by linarith)⟩

theorem perfect_cue_restoration (s : ℝ) (hs : 0 ≤ s) :
    (16/7)*effortDemand (7/16) s ≤ restoredDemand (7/16) s := by
  unfold effortDemand restoredDemand
  by_cases h : s ≤ 7/16
  · rw [max_eq_right (by linarith : 0 ≤ (7/16:ℝ)-s)]
    apply le_min
    · linarith
    · apply le_trans _ (le_max_right _ _)
      linarith
  · rw [max_eq_left (by linarith : (7/16:ℝ)-s ≤ 0)]
    simp

theorem imperfect_cue_restoration (s : ℝ) (hs : 0 ≤ s) :
    4*effortDemand (19/80) s ≤ restoredDemand (19/80) s := by
  unfold effortDemand restoredDemand
  by_cases h : s ≤ 19/80
  · rw [max_eq_right (by linarith : 0 ≤ (19/80:ℝ)-s)]
    apply le_min
    · linarith
    · apply le_trans _ (le_max_right _ _)
      linarith
  · rw [max_eq_left (by linarith : (19/80:ℝ)-s ≤ 0)]
    simp

theorem finite_group_bound {I : Type*} [Fintype I] (w s : I → ℝ)
    (g α : ℝ) (hg : 0 ≤ g) (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i)
    (hmass : ∑ i,w i=1/2)
    (hpoint : ∀ i, α*effortDemand g (s i) ≤ restoredDemand g (s i)) :
    0 ≤ ∑ i,w i*effortDemand g (s i) ∧
    (∑ i,w i*effortDemand g (s i)) ≤ g/2 ∧
    α*(∑ i,w i*effortDemand g (s i)) ≤ ∑ i,w i*restoredDemand g (s i) := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (demand_range g (s i) hg (hs i)).1)
  constructor
  · calc
      (∑ i,w i*effortDemand g (s i)) ≤ ∑ i,w i*g := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (demand_range g (s i) hg (hs i)).2 (hw i))
      _ = g/2 := by rw [← Finset.sum_mul,hmass]; ring
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      α*(w i*effortDemand g (s i)) = w i*(α*effortDemand g (s i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpoint i) (hw i)

theorem restoration_envelope (d1 d2 e1 e2 : ℝ)
    (hd1 : 0 ≤ d1 ∧ d1 ≤ 7/32) (hd2 : 0 ≤ d2 ∧ d2 ≤ 19/160)
    (he1 : (16/7)*d1 ≤ e1) (he2 : 4*d2 ≤ e2) :
    0 ≤ d1+d2 ∧ d1+d2 ≤ 27/80 ∧ restorationBound (d1+d2) ≤ e1+e2 := by
  refine ⟨by linarith [hd1.1,hd2.1],by linarith [hd1.2,hd2.2],?_⟩
  unfold restorationBound
  apply max_le
  · linarith [hd2.1,he1,he2]
  · linarith [hd1.2,he1,he2]

theorem finite_restoration_envelope {I J : Type*} [Fintype I] [Fintype J]
    (w1 s1 : I→ℝ) (w2 s2 : J→ℝ)
    (hw1 : ∀ i, 0 ≤ w1 i) (hs1 : ∀ i, 0 ≤ s1 i)
    (hw2 : ∀ j, 0 ≤ w2 j) (hs2 : ∀ j, 0 ≤ s2 j)
    (hh1 : ∑ i,w1 i=1/2) (hh2 : ∑ j,w2 j=1/2) :
    let d1:=∑ i,w1 i*effortDemand (7/16) (s1 i)
    let d2:=∑ j,w2 j*effortDemand (19/80) (s2 j)
    let e1:=∑ i,w1 i*restoredDemand (7/16) (s1 i)
    let e2:=∑ j,w2 j*restoredDemand (19/80) (s2 j)
    0≤d1+d2 ∧ d1+d2≤27/80 ∧ restorationBound (d1+d2)≤e1+e2 := by
  dsimp
  have h1 := finite_group_bound w1 s1 (7/16) (16/7) (by norm_num) hw1 hs1 hh1 (fun i => perfect_cue_restoration (s1 i) (hs1 i))
  have h2 := finite_group_bound w2 s2 (19/80) 4 (by norm_num) hw2 hs2 hh2 (fun i => imperfect_cue_restoration (s2 i) (hs2 i))
  apply restoration_envelope
  · exact ⟨h1.1,by linarith [h1.2.1]⟩
  · exact ⟨h2.1,by linarith [h2.2.1]⟩
  · exact h1.2.2
  · exact h2.2.2

theorem restoration_30_percent : restorationBound (3/10)=33/40 := by
  norm_num [restorationBound, max_def]

theorem envelope_attainment_masses (d : ℝ) (hd : 0≤d ∧ d≤27/80) :
    ∃ w1 w2 : ℝ, 0≤w1 ∧ w1≤1/2 ∧ 0≤w2 ∧ w2≤1/2 ∧
      w1*(7/16)+w2*(19/80)=d ∧ w1+w2*(19/20)=restorationBound d := by
  by_cases h : d≤7/32
  · refine ⟨(16/7)*d,0,by nlinarith [hd.1],by linarith,by norm_num,by norm_num,by ring,?_⟩
    unfold restorationBound
    rw [max_eq_left (by linarith)]
    ring
  · refine ⟨1/2,(80/19)*(d-7/32),by norm_num,by norm_num,
      by linarith,by linarith [hd.2],by ring,?_⟩
    unfold restorationBound
    rw [max_eq_right (by linarith)]
    ring

def optionValue (b h m : ℝ) : ℝ := max 0 (h-(m-b)^2/2)

theorem option_interpolation (b h d e m : ℝ) (hd : d≤m) (he : m≤e) (hde : d<e) :
    optionValue b h m ≤ (e-m)/(e-d)*optionValue b h d+
      (m-d)/(e-d)*optionValue b h e+(m-d)*(e-m)/2 := by
  have hp : 0<e-d := sub_pos.mpr hde
  have h1 : 0≤(e-m)/(e-d) := div_nonneg (sub_nonneg.mpr he) hp.le
  have h2 : 0≤(m-d)/(e-d) := div_nonneg (sub_nonneg.mpr hd) hp.le
  have h3 := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr he)
  unfold optionValue
  apply max_le
  · positivity
  · have hh1 := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (h-(d-b)^2/2)) h1
    have hh2 := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (h-(e-b)^2/2)) h2
    have hEq : h-(m-b)^2/2 =
      (e-m)/(e-d)*(h-(d-b)^2/2)+(m-d)/(e-d)*(h-(e-b)^2/2)+(m-d)*(e-m)/2 := by
        field_simp [ne_of_gt hp]; ring
    rw [hEq]
    linarith

theorem grid_interval_error (d e m : ℝ) :
    (m-d)*(e-m)/2≤(e-d)^2/8 := by
  nlinarith [sq_nonneg (2*m-d-e)]

theorem grid_constant : ((1/8:ℝ)^2/8)=1/512 := by norm_num

end
end ViramelisIV

#print axioms ViramelisIV.demand_range
#print axioms ViramelisIV.perfect_cue_restoration
#print axioms ViramelisIV.imperfect_cue_restoration
#print axioms ViramelisIV.finite_group_bound
#print axioms ViramelisIV.restoration_envelope
#print axioms ViramelisIV.finite_restoration_envelope
#print axioms ViramelisIV.restoration_30_percent
#print axioms ViramelisIV.envelope_attainment_masses
#print axioms ViramelisIV.option_interpolation
#print axioms ViramelisIV.grid_interval_error
#print axioms ViramelisIV.grid_constant
