module
public import ACFilippovBounds

@[expose] public section


open Set Filter MeasureTheory
namespace ViramelisIV
noncomputable section

theorem ac_finite_wall_hit (m : ℝ→ℝ) (s T a δ : ℝ)
    (hst : s<T) (hcm : AbsolutelyContinuousOnInterval m s T)
    (hd : ∀ᵐ t ∂volume,t∈Icc s T → (m t<a → δ≤deriv m t) ∧ (a<m t → deriv m t≤ -δ))
    (hstart : |m s-a|≤δ*(T-s)) :
    ∃ t∈Icc s T,m t=a := by
  have hc : ContinuousOn m (Icc s T) := by simpa only [uIcc_of_le hst.le] using hcm.continuousOn
  by_contra hn
  have hs : m s≠a := fun he=>hn ⟨s,⟨le_rfl,hst.le⟩,he⟩
  rcases lt_or_gt_of_ne hs with hlow|hhigh
  · have hall : ∀ t∈Icc s T,m t<a := by
      intro t ht
      by_contra hneg
      push Not at hneg
      obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht.1
        (hc.mono (Icc_subset_Icc_right ht.2)) (show a∈Icc (m s) (m t) from ⟨hlow.le,hneg⟩)
      exact hn ⟨u,⟨hu.1,le_trans hu.2 ht.2⟩,hu'⟩
    have hh := ac_deriv_lower_bound m s T δ hst.le hcm (by
      filter_upwards [hd] with t ht
      exact fun hu=>(ht hu).1 (hall t hu))
    rw [abs_of_nonpos (sub_nonpos.mpr hlow.le)] at hstart
    linarith [hall T ⟨hst.le,le_rfl⟩]
  · have hall : ∀ t∈Icc s T,a<m t := by
      intro t ht
      by_contra hneg
      push Not at hneg
      obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' ht.1
        (hc.mono (Icc_subset_Icc_right ht.2)) (show a∈Icc (m t) (m s) from ⟨hneg,hhigh.le⟩)
      exact hn ⟨u,⟨hu.1,le_trans hu.2 ht.2⟩,hu'⟩
    have hh := ac_deriv_upper_bound m s T (-δ) hst.le hcm (by
      filter_upwards [hd] with t ht
      exact fun hu=>(ht hu).2 (hall t hu))
    rw [abs_of_nonneg (sub_nonneg.mpr hhigh.le)] at hstart
    linarith [hall T ⟨hst.le,le_rfl⟩]

theorem ac_wall_capture_neighborhood (a b c k η z : ℝ)
    (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1) (hη : 0<η) (hA : activeB b k z a < 0) (hI : 0 < inactiveB k a) :
    ∃ r>0,∀ (x m B : ℝ→ℝ) (s : ℝ),interiorACFilippovAfter a b c k η s x m B →
      |x s-z|<r → |m s-a|<r →
      ∃ t≥s,m t=a ∧ activeB b k (x t) a < 0 := by
  let C:=1+|c|+η*(2+|k|)
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨δ,hδ,R,hR,hF⟩ := wall_field_strict_near a b k η z ha hη hA hI
  let τ:=R/(4*C)
  have hτ : 0<τ := div_pos hR (by positivity)
  have hCτ : C*τ=R/4 := by unfold τ; field_simp [hC.ne']
  let r:=min (R/4) (δ*τ/2)
  have hr : 0<r := lt_min (by positivity) (by positivity)
  refine ⟨r,hr,?_⟩
  intro x m B s hsol hx hm
  have hnear : ∀ t∈Icc s (s+τ), |x t-z|<R ∧ |m t-a|<R := by
    intro t ht
    have ht' : C*(t-s)≤R/4 := by rw [←hCτ]; exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC.le
    have hx' := lt_of_lt_of_le hx (min_le_left (R/4) (δ*τ/2))
    have hm' := lt_of_lt_of_le hm (min_le_left (R/4) (δ*τ/2))
    have hxt := abs_add_le (x t-x s) (x s-z)
    have hmt := abs_add_le (m t-m s) (m s-a)
    ring_nf at hxt hmt
    obtain ⟨hxB,hmB⟩:=ac_filippov_speed_bound a b c k η s x m B ha.1 hb hη hsol t ht.1
    have h1 : (1+|c|)*(t-s)≤C*(t-s) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [show 0≤η*(2+|k|) by positivity]) (sub_nonneg.mpr ht.1)
    have h2 : η*(2+|k|)*(t-s)≤C*(t-s) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg c]) (sub_nonneg.mpr ht.1)
    constructor <;> linarith
  have hstart : |m s-a|≤δ*((s+τ)-s) := by
    have hh := lt_of_lt_of_le hm (min_le_right (R/4) (δ*τ/2))
    have hd := mul_pos hδ hτ
    ring_nf
    linarith
  have hst : s<s+τ := by linarith
  obtain ⟨_,hac,hd⟩:=hsol.2 (s+τ) hst.le
  have he : ∀ᵐ t ∂volume,t∈Icc s (s+τ) →
      (m t<a → δ≤deriv m t) ∧ (a<m t → deriv m t≤ -δ) := by
    filter_upwards [hd] with t ht
    intro hu
    obtain ⟨_,hmd,hB⟩:=ht hu
    rw [hmd.deriv]
    constructor
    · intro hlt
      rw [hB.1 hlt]
      exact (hF (x t) (m t) (hnear t hu).1 (hnear t hu).2).2
    · intro hlt
      rw [hB.2.1 hlt]
      exact (hF (x t) (m t) (hnear t hu).1 (hnear t hu).2).1
  obtain ⟨t,ht,he'⟩:=ac_finite_wall_hit m s (s+τ) a δ hst hac he hstart
  have hneg := (hF (x t) (m t) (hnear t ht).1 (hnear t ht).2).1
  rw [he'] at hneg
  have hMa : 0<η*M a := mul_pos hη (mul_pos ha.1 (sub_pos.mpr ha.2))
  refine ⟨t,ht.1,he',?_⟩
  by_contra hn
  push Not at hn
  linarith [mul_nonneg hMa.le hn]

end
end ViramelisIV
#print axioms ViramelisIV.ac_finite_wall_hit
#print axioms ViramelisIV.ac_wall_capture_neighborhood
