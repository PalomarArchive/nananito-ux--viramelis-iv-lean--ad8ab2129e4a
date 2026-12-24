module
public import ShootingCancellation

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem positive_improper_integral (f : ℝ→ℝ) (s I : ℝ)
    (hint : ∀ t≥s,IntervalIntegrable f volume s t)
    (hpos : ∀ t>s,0<f t)
    (hlim : Tendsto (fun t=>∫ u in s..t,f u) atTop (𝓝 I)) : 0<I := by
  let T:=s+1
  have hT : s<T := by dsimp [T]; linarith
  have hpos' := intervalIntegral.intervalIntegral_pos_of_pos_on (hint T hT.le)
    (fun z hz=>hpos z hz.1) hT
  have hle : (∫ u in s..T,f u)≤I := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop T] with t ht
    have hi : IntervalIntegrable f volume T t := (hint t (le_trans hT.le ht)).mono_set (by rw [uIcc_of_le ht,uIcc_of_le (le_trans hT.le ht)]; exact Icc_subset_Icc_left hT.le)
    have hnon : 0≤∫ u in T..t,f u := by
      apply intervalIntegral.integral_nonneg ht
      intro u hu
      exact (hpos u (lt_of_lt_of_le hT hu.1)).le
    have h := intervalIntegral.integral_add_adjacent_intervals (hint T hT.le) hi
    linarith
  linarith

theorem shooting_cost_integral_positive (x m E : ℝ→ℝ) (s b k η Ic : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η)
    (hstate : ∀ t>s,0<E t ∧ 0<m t ∧ m t<b ∧ x t<shootingF b k (m t))
    (hint : ∀ t≥s,IntervalIntegrable (fun u=>E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) volume s t)
    (hlim : Tendsto (fun t=>∫ u in s..t,E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) atTop (𝓝 Ic)) :
    0<Ic := by
  apply positive_improper_integral _ s Ic hint _ hlim
  intro u hu
  obtain ⟨hE,hm,hmb,hw⟩ := hstate u hu
  exact div_pos (mul_pos hE (sub_pos.mpr hw))
    (mul_pos (mul_pos hη (mul_pos hm (sub_pos.mpr (lt_trans hmb hb.2)))) (sub_pos.mpr hmb))

theorem shooting_pair_decomposition_positive (paired tail : ℝ→ℝ) (zmin z0 Ik : ℝ)
    (horder : zmin<z0) (hint : IntervalIntegrable paired volume zmin z0)
    (hpair : ∀ z∈Ioo zmin z0,0<paired z)
    (htail : ∀ z≥z0,0≤tail z)
    (hlim : Tendsto (fun t=>(∫ z in zmin..z0,paired z)+(∫ z in z0..t,tail z)) atTop (𝓝 Ik)) :
    0<Ik := by
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on hint hpair horder
  have hle : (∫ z in zmin..z0,paired z)≤Ik := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop z0] with t ht
    have h : 0≤∫ z in z0..t,tail z := intervalIntegral.integral_nonneg ht (fun z hz=>htail z hz.1)
    linarith
  linarith

theorem shooting_parameter_derivative_positive (Ik Ic El wl kprime : ℝ)
    (hIk : 0<Ik) (hIc : 0<Ic) (hEl : 0<El) (hwl : 0<wl)
    (hchain : (Ik/(El*wl))*kprime-Ic/(El*wl)=0) :
    kprime=Ic/Ik ∧ 0<kprime := by
  have hden : 0<El*wl := mul_pos hEl hwl
  have hh : Ik*kprime=Ic := by
    field_simp [hden.ne'] at hchain
    linarith
  have he : kprime=Ic/Ik := (eq_div_iff hIk.ne').mpr (by linarith only [hh])
  exact ⟨he,by rw [he]; exact div_pos hIc hIk⟩

end
end ViramelisIV
#print axioms ViramelisIV.positive_improper_integral
#print axioms ViramelisIV.shooting_cost_integral_positive
#print axioms ViramelisIV.shooting_pair_decomposition_positive
#print axioms ViramelisIV.shooting_parameter_derivative_positive
