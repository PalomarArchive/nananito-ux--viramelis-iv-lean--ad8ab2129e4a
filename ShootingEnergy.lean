module
public import ShootingIntegralSign

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_F_strictMono (b k : ℝ) (hb : 0<b) (hk : k<1/(2*b)) :
    StrictMonoOn (shootingF b k) (Ioo 0 b) := by
  intro u hu v hv huv
  unfold shootingF
  linarith [mul_lt_mul_of_pos_left (shooting_h_strictMono b hb hu hv huv) (sub_pos.mpr hk)]

theorem shooting_g_sign (b H c η m l : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hm : 0<m ∧ m<b) (hl : 0<l ∧ l<b)
    (hf : activeF b H c l=0) :
    (shootingG b H c η m<0 ↔ m<l) ∧ (0<shootingG b H c η m ↔ l<m) ∧
    (shootingG b H c η m=0 ↔ m=l) := by
  have he : activeF b H c m=(m-l)*(2*b-m-l)/2 := by unfold activeF at *; nlinarith
  have hD : 0<η*M m*(b-m) := by unfold M; exact mul_pos (mul_pos hη (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb.2)))) (sub_pos.mpr hm.2)
  have hz : 0<2*b-m-l := by linarith [hm.2,hl.2]
  unfold shootingG
  rw [he]
  refine ⟨?_,?_,?_⟩
  · rw [div_lt_iff₀ hD,zero_mul,div_lt_iff₀ (by norm_num : (0:ℝ)<2),zero_mul]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hn) hz.le)) h
    · intro h
      exact mul_neg_of_neg_of_pos (sub_neg.mpr h) hz
  · rw [lt_div_iff₀ hD,zero_mul,lt_div_iff₀ (by norm_num : (0:ℝ)<2),zero_mul]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hz.le)) h
    · intro h
      exact mul_pos (sub_pos.mpr h) hz
  · rw [div_eq_zero_iff,div_eq_zero_iff,mul_eq_zero,sub_eq_zero]
    simp [hz.ne',hD.ne']

theorem shooting_energy_derivative_rescaled (x m : ℝ→ℝ) (t b H c k η l : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hf : activeF b H c l=0)
    (hx : 0<x t ∧ x t<1) (hm : 0<m t ∧ m t<b)
    (hxd : HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : HasDerivAt m (shootingF b k (m t)-x t) t) :
    HasDerivAt (fun z=>activeEnergy b l (shootingF b k l) η (x z) (m z))
      ((shootingF b k (m t)-shootingF b k l)*shootingG b H c η (m t)) t := by
  have h1 := entropy_derivative_along x t (shootingF b k l) _ hx hxd
  have h2 := (strip_potential_deriv b H c η (m t) l hb hη.ne'
      ⟨hm.1,lt_trans hm.2 hb.2⟩ hm.2.ne).comp t hmd
  have h := (h1.add h2).sub_const (stripPotential b l η l)
  convert h using 1
  · rfl
  · simp only [hf,sub_zero]
    unfold shootingG
    have hM : M (m t)≠0 := by unfold M; exact (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb.2))).ne'
    field_simp [hη.ne',hM,sub_ne_zero.mpr hm.2.ne,sub_ne_zero.mpr hm.2.ne']
    ring

theorem shooting_energy_increasing_path (x m : ℝ→ℝ) (s b H c k η l : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hk : k<1/(2*b)) (hl : 0<l ∧ l<b)
    (hf : activeF b H c l=0)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<b))
    (hxd : ∀ t≥s,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (shootingF b k (m t)-x t) t) :
    ∀ t u, s≤t → t≤u →
      activeEnergy b l (shootingF b k l) η (x t) (m t)≤activeEnergy b l (shootingF b k l) η (x u) (m u) := by
  apply path_monotone _ (fun t=>(shootingF b k (m t)-shootingF b k l)*shootingG b H c η (m t)) s
  · intro t ht
    exact shooting_energy_derivative_rescaled x m t b H c k η l hb hη hf (hstate t ht).1 (hstate t ht).2 (hxd t ht) (hmd t ht)
  · intro t ht
    by_cases he : m t=l
    · simp [he]
    · have h := (hstate t ht).2
      exact (shooting_energy_increasing b H c k η (x t) (m t) l hb.1.ne' h hl hη (lt_trans h.2 hb.2) hk hf he).le

theorem shooting_energy_nullcline_derivative (b H c k η l m : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hf : activeF b H c l=0)
    (hm : 0<m ∧ m<b) (hFm : 0<shootingF b k m ∧ shootingF b k m<1) :
    HasDerivAt (fun z=>activeEnergy b l (shootingF b k l) η (shootingF b k z) z)
      ((shootingF b k m-shootingF b k l)/X (shootingF b k m)*shootingSlope b k m+shootingG b H c η m) m := by
  have h1 := (entropy_deriv (shootingF b k l) (shootingF b k m) hFm).comp m (shootingF_derivative b k m hm.2.ne)
  have h2 := strip_potential_deriv b H c η m l hb hη.ne' ⟨hm.1,lt_trans hm.2 hb.2⟩ hm.2.ne
  have h := (h1.add h2).sub_const (stripPotential b l η l)
  convert h using 1
  · rfl
  · rw [hf,sub_zero]
    unfold shootingG
    have hM : M m≠0 := by unfold M; exact (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb.2))).ne'
    field_simp [hη.ne',hM,sub_ne_zero.mpr hm.2.ne,sub_ne_zero.mpr hm.2.ne']
    ring

theorem shooting_nullcline_energy_decreases (b H c k η a l m : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hk : k<1/(2*b))
    (ha : 0<a ∧ a<m) (hm : m≤l) (hl : l<b)
    (hf : activeF b H c l=0) (hFa : 0<shootingF b k a) (hFl : shootingF b k l<1) :
    activeEnergy b l (shootingF b k l) η (shootingF b k m) m
      < activeEnergy b l (shootingF b k l) η (shootingF b k a) a := by
  have hF := shooting_F_strictMono b k hb.1 hk
  let V:=fun z=>activeEnergy b l (shootingF b k l) η (shootingF b k z) z
  let V' := fun z=>(shootingF b k z-shootingF b k l)/X (shootingF b k z)*shootingSlope b k z+shootingG b H c η z
  have hstate : ∀ z∈Icc a m, (0<z ∧ z<b) ∧ (0<shootingF b k z ∧ shootingF b k z<1) := by
    intro z hz
    have hz' : z∈Ioo 0 b := ⟨lt_of_lt_of_le ha.1 hz.1,lt_of_le_of_lt (le_trans hz.2 hm) hl⟩
    have ha' : a∈Ioo 0 b := ⟨ha.1,by linarith [ha.2,hm,hl]⟩
    have hl' : l∈Ioo 0 b := ⟨by linarith [ha.1,ha.2,hm],hl⟩
    exact ⟨hz',lt_of_lt_of_le hFa (hF.monotoneOn ha' hz' hz.1),lt_of_le_of_lt (hF.monotoneOn hz' hl' (le_trans hz.2 hm)) hFl⟩
  have hd : ∀ z∈Icc a m,HasDerivAt V (V' z) z := by
    intro z hz
    exact shooting_energy_nullcline_derivative b H c k η l z hb hη hf (hstate z hz).1 (hstate z hz).2
  apply derivative_negative_endpoint V V' a m ha.2 (fun z hz=>(hd z hz).continuousAt.continuousWithinAt)
    (fun z hz=>hd z ⟨hz.1.le,hz.2.le⟩)
  intro z hz
  have hh := hstate z ⟨hz.1.le,hz.2.le⟩
  have hl' : l∈Ioo 0 b := ⟨by linarith [ha.1,ha.2,hm],hl⟩
  have hFdiff := sub_neg.mpr (hF hh.1 hl' (lt_of_lt_of_le hz.2 hm))
  have hX : 0<X (shootingF b k z) := by unfold X; exact mul_pos hh.2.1 (sub_pos.mpr hh.2.2)
  have hSlope : 0<shootingSlope b k z := lt_of_lt_of_le (div_pos (sub_pos.mpr hk) hb.1) (shooting_slope_lower_bound b k z hb.1 hk ⟨hh.1.1.le,hh.1.2⟩)
  have hg := (shooting_g_sign b H c η z l hb hη hh.1 hl' hf).1.mpr (lt_of_lt_of_le hz.2 hm)
  exact add_neg (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hFdiff hX) hSlope) hg

end
end ViramelisIV
#print axioms ViramelisIV.shooting_F_strictMono
#print axioms ViramelisIV.shooting_g_sign
#print axioms ViramelisIV.shooting_energy_derivative_rescaled
#print axioms ViramelisIV.shooting_energy_increasing_path
#print axioms ViramelisIV.shooting_energy_nullcline_derivative
#print axioms ViramelisIV.shooting_nullcline_energy_decreases
