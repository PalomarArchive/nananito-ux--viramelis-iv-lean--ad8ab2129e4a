module
public import FilippovNearbyCapture
public import FilippovTangentCapture

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem interior_filippov_speed (a b c k η x m B : ℝ)
    (ha : 0<a) (hb : 0<b ∧ b<1) (hη : 0<η)
    (hx : 0<x ∧ x<1) (hm : 0<m ∧ m<1)
    (hB : fullFilippovNormal a b k x m B) :
    |X x*fullF a c m|≤1+|c| ∧ |η*M m*B|≤η*(2+|k|) := by
  have hX : |X x|≤1 := by
    unfold X
    rw [abs_of_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))]
    nlinarith [sq_nonneg x]
  have hM : |M m|≤1 := by
    unfold M
    rw [abs_of_nonneg (mul_nonneg hm.1.le (sub_nonneg.mpr hm.2.le))]
    nlinarith [sq_nonneg m]
  have hF : |fullF a c m|≤1+|c| := by
    unfold fullF fullGain
    have hmax0 : 0≤max 0 (m-a) := le_max_left _ _
    have hmax1 : max 0 (m-a)≤1 := max_le (by norm_num) (by linarith [hm.2])
    calc
      |(1-m)*max 0 (m-a)/2-c| ≤ |(1-m)*max 0 (m-a)/2|+|c| := abs_sub _ _
      _ ≤ 1+|c| := by
        rw [abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hm.2.le) hmax0) (by norm_num))]
        have hh := mul_le_mul_of_nonneg_left hmax1 (sub_nonneg.mpr hm.2.le)
        linarith [hm.1]
  have hkm : |k*m|≤|k| := by
    rw [abs_mul,abs_of_nonneg hm.1.le]
    exact mul_le_of_le_one_right (abs_nonneg _) hm.2.le
  have hj : |x*(m-b)|≤1 := by
    rw [abs_mul,abs_of_nonneg hx.1.le]
    have hmb : |m-b|≤1 := abs_le.mpr ⟨by linarith [hm.1,hb.2],by linarith [hm.2,hb.1]⟩
    calc
      x*|m-b|≤ 1*1 := mul_le_mul hx.2.le hmb (abs_nonneg _) (by norm_num)
      _=1 := one_mul 1
  have hi : |1/2-k*m|≤1/2+|k| := by
    have hh := abs_sub (1/2:ℝ) (k*m)
    norm_num only [abs_of_nonneg (show 0≤(1/2:ℝ) by norm_num)] at hh
    linarith
  have hbb : |activeB b k x m|≤2+|k| := by
    unfold activeB
    linarith [abs_add_le (1/2-k*m) (x*(m-b))]
  have hib : |inactiveB k m|≤2+|k| := by unfold inactiveB; linarith
  have hBn : |B|≤2+|k| := by
    rcases lt_trichotomy m a with hl|he|hg
    · rw [hB.1 hl]; exact hib
    · exact abs_le.mpr ⟨le_trans (abs_le.mp hbb).1 (hB.2.2 he).1,le_trans (hB.2.2 he).2 (abs_le.mp hib).2⟩
    · rw [hB.2.1 hg]; exact hbb
  constructor
  · rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hX hF (abs_nonneg _) (show (0:ℝ)≤1 by norm_num)
  · rw [abs_mul,abs_mul,abs_of_nonneg hη.le]
    calc
      η*|M m| * |B| ≤ η*1*(2+|k|) := mul_le_mul (mul_le_mul_of_nonneg_left hM hη.le) hBn (abs_nonneg _) (by positivity)
      _ = _ := by ring

theorem local_capture_to_tangent (a b c k η z : ℝ)
    (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1) (hab : a<b)
    (hη : 0<η) (hc : 0<c) (hA : activeB b k z a < 0) (hI : 0 < inactiveB k a) :
    ∃ r>0,∀ (x m B : ℝ→ℝ) (s : ℝ),
      Continuous x → Continuous m →
      (∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1)) →
      (∀ t≥s,HasDerivWithinAt x (X (x t)*fullF a c (m t)) (Ioi t) t) →
      (∀ t≥s,HasDerivWithinAt m (η*M (m t)*B t) (Ioi t) t) →
      (∀ t≥s,fullFilippovNormal a b k (x t) (m t) (B t)) →
      |x s-z|<r → |m s-a|<r →
      ∃ T>s, m T=a ∧ x T=(1/2-k*a)/(b-a) := by
  let C:=1+|c|+η*(2+|k|)
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨r,hr,hcap⟩ := wall_capture_neighborhood a b k η z C ha hη hA hI hC
  refine ⟨r,hr,?_⟩
  intro x m B s hcx hcm hstate hxd hmd hB hx hm
  have hvel (t : ℝ) (ht : s≤t) := interior_filippov_speed a b c k η (x t) (m t) (B t) ha.1 hb hη (hstate t ht).1 (hstate t ht).2 (hB t ht)
  have hxb : ∀ t≥s,|x t-x s|≤C*(t-s) := by
    intro t ht
    apply right_deriv_abs_bound x _ s t C ht hcx.continuousOn (fun u hu=>hxd u hu.1.le)
    intro u hu
    have h1 := (hvel u hu.1.le).1
    unfold C
    linarith [mul_nonneg hη.le (show 0≤2+|k| by positivity)]
  have hmb : ∀ t≥s,|m t-m s|≤C*(t-s) := by
    intro t ht
    apply right_deriv_abs_bound m _ s t C ht hcm.continuousOn (fun u hu=>hmd u hu.1.le)
    intro u hu
    have h1 := (hvel u hu.1.le).2
    unfold C
    linarith [abs_nonneg c]
  obtain ⟨t,ht,he,hneg⟩ := hcap x m B s hcm hxb hmb hmd hB hx hm
  have hstart : (1/2-k*a)/(b-a)<x t := by
    apply (div_lt_iff₀ (sub_pos.mpr hab)).mpr
    unfold activeB at hneg
    linarith
  obtain ⟨T,hT,hxT,hwall,_⟩ := filippov_wall_reaches_tangent x m B t a b k c η ha hab hη hc hI hcx hcm he
    (fun u hu=>hstate u (le_trans ht hu)) (fun u hu=>hxd u (le_trans ht hu))
    (fun u hu=>hmd u (le_trans ht hu)) (fun u hu=>hB u (le_trans ht hu)) hstart
  exact ⟨T,lt_of_le_of_lt ht hT,hwall T ⟨hT.le,le_rfl⟩,hxT⟩

end
end ViramelisIV
#print axioms ViramelisIV.interior_filippov_speed
#print axioms ViramelisIV.local_capture_to_tangent