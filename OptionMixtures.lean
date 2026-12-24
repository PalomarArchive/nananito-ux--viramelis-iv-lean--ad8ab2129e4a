module
public import ProjectionExample
public import OptionValue

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

def finiteOptionValue {I : Type*} [Fintype I] (w b h : I → ℝ) (m : ℝ) : ℝ :=
  ∑ i,w i*optionValue (b i) (h i) m

theorem finite_option_interpolation {I : Type*} [Fintype I]
    (w b h : I → ℝ) (hw : probabilityVector w) (d e m : ℝ)
    (hd : d≤m) (he : m≤e) (hde : d<e) :
    finiteOptionValue w b h m ≤ (e-m)/(e-d)*finiteOptionValue w b h d+
      (m-d)/(e-d)*finiteOptionValue w b h e+(m-d)*(e-m)/2 := by
  unfold finiteOptionValue
  calc
    _ ≤ ∑ i, w i*((e-m)/(e-d)*optionValue (b i) (h i) d+
        (m-d)/(e-d)*optionValue (b i) (h i) e+(m-d)*(e-m)/2) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (option_interpolation _ _ _ _ _ hd he hde) (hw.1 i))
    _ = ∑ i, (((e-m)/(e-d))*(w i*optionValue (b i) (h i) d)+
        ((m-d)/(e-d))*(w i*optionValue (b i) (h i) e)+w i*((m-d)*(e-m)/2)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hw.2,one_mul]

theorem finite_grid_peak_bound {I : Type*} [Fintype I]
    (w b h : I → ℝ) (hw : probabilityVector w) (d e m H M : ℝ)
    (hd : d≤m) (he : m≤e) (hde : d<e) (hH : e-d≤H)
    (hl : finiteOptionValue w b h d ≤ M) (hr : finiteOptionValue w b h e ≤ M) :
    finiteOptionValue w b h m ≤ M+H^2/8 := by
  have hp : 0 < e-d := sub_pos.mpr hde
  have h1 : 0 ≤ (e-m)/(e-d) := div_nonneg (by linarith) hp.le
  have h2 : 0 ≤ (m-d)/(e-d) := div_nonneg (by linarith) hp.le
  have hsum : (e-m)/(e-d)+(m-d)/(e-d)=1 := by field_simp [hp.ne']; ring
  have hi := finite_option_interpolation w b h hw d e m hd he hde
  have hleft := mul_le_mul_of_nonneg_left hl h1
  have hright := mul_le_mul_of_nonneg_left hr h2
  have hs : (e-m)/(e-d)*M+(m-d)/(e-d)*M=M := by rw [← add_mul,hsum,one_mul]
  have herror := grid_interval_error d e m
  have herror' : (e-d)^2/8 ≤ H^2/8 := by nlinarith [mul_nonneg (show 0≤H-(e-d) by linarith) (show 0≤H+(e-d) by linarith)]
  linarith

theorem linked_option_identity (a c m : ℝ) (hm : 0≤m ∧ m≤1) (hc : 0≤c) :
    max 0 ((1-m)*max 0 (m-a)/2-c) =
      optionValue ((1+a)/2) ((1-a)^2/8-c) m := by
  unfold optionValue
  have hIdentity : (1-a)^2/8-c-(m-(1+a)/2)^2/2 = (1-m)*(m-a)/2-c := by ring
  rw [hIdentity]
  by_cases h : 0≤m-a
  · rw [max_eq_right h]
  · have hh : (1-m)*(m-a)≤0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge h)
    rw [max_eq_left (le_of_not_ge h)]
    simp only [mul_zero,zero_div,zero_sub]
    rw [max_eq_left (by linarith : -c≤0),max_eq_left (by linarith : (1-m)*(m-a)/2-c≤0)]

theorem linked_option_monotone_left (a c m n : ℝ) (ha : 0≤a) (_hm : 0≤m)
    (hmn : m≤n) (hn : n≤1/2) :
    optionValue ((1+a)/2) ((1-a)^2/8-c) m ≤ optionValue ((1+a)/2) ((1-a)^2/8-c) n := by
  unfold optionValue
  apply max_le_max_left
  nlinarith [mul_nonneg (show 0≤n-m by linarith) (show 0≤1+a-m-n by linarith)]

theorem sharp_grid_type_cost (d e : ℝ) (hd : 1/2≤d) (he : e≤1) (hde : d<e) :
    let b := (d+e)/2
    let a := 2*b-1
    let c := (1-a)^2/8-(e-d)^2/8
    0≤a ∧ a≤1 ∧ 0≤c ∧ optionValue b ((1-a)^2/8-c) b = (e-d)^2/8 := by
  dsimp
  have h1 : 0≤1-(d+e)/2-(e-d)/2 := by linarith
  have h2 : 0≤1-(d+e)/2+(e-d)/2 := by linarith
  refine ⟨by linarith,by linarith,by nlinarith [mul_nonneg h1 h2],?_⟩
  unfold optionValue
  have hh : (1-(2*((d+e)/2)-1))^2/8 -
      ((1-(2*((d+e)/2)-1))^2/8-(e-d)^2/8) - ((d+e)/2-(d+e)/2)^2/2 = (e-d)^2/8 := by ring
  rw [hh,max_eq_right (by positivity)]

theorem sharp_grid_zero_outside (d e m : ℝ) (hde : d≤e) (hm : m≤d ∨ e≤m) :
    optionValue ((d+e)/2) ((e-d)^2/8) m=0 := by
  unfold optionValue
  apply max_eq_left
  rcases hm with hm|hm
  · nlinarith [mul_nonneg (show 0≤d-m by linarith) (show 0≤e-m by linarith)]
  · nlinarith [mul_nonneg (show 0≤m-d by linarith) (show 0≤m-e by linarith)]

theorem option_component_positive (b radius m : ℝ) (hr : 0<radius) :
    0 < optionValue b (radius^2/2) m ↔ |m-b|<radius := by
  unfold optionValue
  rw [lt_max_iff]
  simp only [lt_self_iff_false,false_or,abs_lt]
  constructor
  · intro h
    constructor
    · by_contra hn
      push Not at hn
      nlinarith [mul_nonneg (show 0≤-(m-b)-radius by linarith) (show 0≤-(m-b)+radius by linarith)]
    · by_contra hn
      push Not at hn
      nlinarith [mul_nonneg (show 0≤m-b-radius by linarith) (show 0≤m-b+radius by linarith)]
  · rintro ⟨hl,hu⟩
    nlinarith [mul_pos (show 0<radius-(m-b) by linarith) (show 0<radius+(m-b) by linarith)]

theorem option_component_separated {I : Type*} [Fintype I]
    (w b : I → ℝ) (radius m : ℝ) (hr : 0<radius)
    (i : I) (_hi : |m-b i|<radius) (hother : ∀ j, j≠i → radius≤|m-b j|) :
    finiteOptionValue w b (fun _ => radius^2/2) m = w i*optionValue (b i) (radius^2/2) m := by
  classical
  unfold finiteOptionValue
  apply Finset.sum_eq_single i
  · intro j hj hji
    have hh : ¬ 0 < optionValue (b j) (radius^2/2) m :=
      fun hp => (not_lt_of_ge (hother j hji)) ((option_component_positive _ _ _ hr).mp hp)
    have hz : optionValue (b j) (radius^2/2) m = 0 :=
      le_antisymm (le_of_not_gt hh) (le_max_left _ _)
    rw [hz,mul_zero]
  · simp

theorem option_mixture_superlevel {I : Type*} [Fintype I]
    (b : I → ℝ) (radius k m : ℝ) (hr : 0<radius) (hk : 0<k)
    (w : ℝ) (hw : 0<w)
    (hsep : ∀ i j, i≠j → 2*radius≤|b i-b j|) :
    k < finiteOptionValue (fun _ => w) b (fun _ => radius^2/2) m ↔
      ∃ i, k < w*optionValue (b i) (radius^2/2) m := by
  classical
  have hup : ∀ i, |m-b i|<radius → ∀ j, j≠i → radius≤|m-b j| := by
    intro i hi j hji
    by_contra hn
    push Not at hn
    have ht := abs_add_le (b j-m) (m-b i)
    rw [show b j-m+(m-b i)=b j-b i by ring,abs_sub_comm (b j) m] at ht
    have hh := hsep j i hji
    linarith
  constructor
  · intro h
    by_cases H : ∃ i, |m-b i|<radius
    · obtain ⟨i,hi⟩ := H
      rw [option_component_separated _ _ _ _ hr i hi (hup i hi)] at h
      exact ⟨i,h⟩
    · push Not at H
      have hz : finiteOptionValue (fun _ : I => w) b (fun _ => radius^2/2) m = 0 := by
        unfold finiteOptionValue
        apply Finset.sum_eq_zero
        intro i hi
        have hh : ¬ 0<optionValue (b i) (radius^2/2) m :=
          fun hh => (not_lt_of_ge (H i)) ((option_component_positive _ _ _ hr).mp hh)
        rw [show optionValue (b i) (radius^2/2) m=0 from le_antisymm (le_of_not_gt hh) (le_max_left _ _),mul_zero]
      rw [hz] at h
      linarith
  · rintro ⟨i,hi⟩
    have hp : 0 < optionValue (b i) (radius^2/2) m := by
      by_contra hn
      push Not at hn
      have hh := mul_nonpos_of_nonneg_of_nonpos hw.le hn
      linarith
    have h := (option_component_positive _ _ _ hr).mp hp
    rw [option_component_separated _ _ _ _ hr i h (hup i h)]
    exact hi

end
end ViramelisIV
#print axioms ViramelisIV.finite_option_interpolation
#print axioms ViramelisIV.finite_grid_peak_bound
#print axioms ViramelisIV.linked_option_identity
#print axioms ViramelisIV.linked_option_monotone_left
#print axioms ViramelisIV.sharp_grid_type_cost
#print axioms ViramelisIV.sharp_grid_zero_outside
#print axioms ViramelisIV.option_component_positive
#print axioms ViramelisIV.option_component_separated
#print axioms ViramelisIV.option_mixture_superlevel
