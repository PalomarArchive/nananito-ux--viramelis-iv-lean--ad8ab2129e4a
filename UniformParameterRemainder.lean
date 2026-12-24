module
public import AncientFamilyDifferentiable

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem scalar_uniform_first_order_remainder (f df : ℝ→ℝ) (a b d e : ℝ)
    (_he : 0≤e)
    (hc : ContinuousOn f (uIcc a b))
    (hder : ∀ t∈uIcc a b,HasDerivAt f (df t) t)
    (hclose : ∀ t∈uIcc a b,|df t-d|≤e) :
    |f b-f a-d*(b-a)|≤e*|b-a| := by
  rcases lt_trichotomy a b with h|h|h
  · have hh : ∃ t∈Ioo a b,df t=(f b-f a)/(b-a) :=
      exists_hasDerivAt_eq_slope f df h (by rwa [uIcc_of_le h.le] at hc)
        (fun t ht=>hder t (by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self ht))
    obtain ⟨t,ht,ht'⟩ := hh
    have hc' := hclose t (by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self ht)
    have heq : f b-f a-d*(b-a)=(df t-d)*(b-a) := by
      have hh := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp ht'
      linarith
    rw [heq,abs_mul]
    exact mul_le_mul_of_nonneg_right hc' (abs_nonneg _)
  · simp [h]
  · have hh : ∃ t∈Ioo b a,df t=(f a-f b)/(a-b) :=
      exists_hasDerivAt_eq_slope f df h (by rwa [uIcc_of_ge h.le] at hc)
        (fun t ht=>hder t (by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self ht))
    obtain ⟨t,ht,ht'⟩ := hh
    have hc' := hclose t (by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self ht)
    have heq : f b-f a-d*(b-a)=(df t-d)*(b-a) := by
      have hh := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp ht'
      linarith
    rw [heq,abs_mul]
    exact mul_le_mul_of_nonneg_right hc' (abs_nonneg _)

theorem two_coordinate_remainder (F Dp Dy : ℝ→ℝ→ℝ) (p q y z e : ℝ)
    (he : 0≤e)
    (hpc : ContinuousOn (fun v=>F v z) (uIcc p q))
    (hyc : ContinuousOn (F p) (uIcc y z))
    (hpd : ∀ v∈uIcc p q,HasDerivAt (fun w=>F w z) (Dp v z) v)
    (hyd : ∀ v∈uIcc y z,HasDerivAt (F p) (Dy p v) v)
    (hpclose : ∀ v∈uIcc p q,|Dp v z-Dp p y|≤e)
    (hyclose : ∀ v∈uIcc y z,|Dy p v-Dy p y|≤e) :
    |F q z-F p y-(Dp p y*(q-p)+Dy p y*(z-y))|≤e*(|q-p|+|z-y|) := by
  have hp := scalar_uniform_first_order_remainder (fun v=>F v z) (fun v=>Dp v z) p q (Dp p y) e he hpc hpd hpclose
  have hy := scalar_uniform_first_order_remainder (F p) (Dy p) y z (Dy p y) e he hyc hyd hyclose
  rw [show F q z-F p y-(Dp p y*(q-p)+Dy p y*(z-y))=
    (F q z-F p z-Dp p y*(q-p))+(F p z-F p y-Dy p y*(z-y)) by ring]
  linarith [abs_add_le (F q z-F p z-Dp p y*(q-p)) (F p z-F p y-Dy p y*(z-y))]

end
end ViramelisIV
#print axioms ViramelisIV.scalar_uniform_first_order_remainder
#print axioms ViramelisIV.two_coordinate_remainder
