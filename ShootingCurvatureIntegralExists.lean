module
public import SignedIntegralBounds

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_curvature_integral_exists (m E : ℝ→ℝ) (a n b H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a) (han : a≤n) (hnb : n<b) (hk : k<shootingK0 b) (hη : 0<η)
    (hm : ∀ t≥0,m t∈Icc a n) (hcm : Continuous m)
    (hE0 : E 0=1) (hEpos : ∀ t≥0,0<E t)
    (hEd : ∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t) :
    ∃ Ik,Tendsto (fun t=>∫ u in 0..t,E u*shootingH b (m u)*shootingG b H c η (m u)) atTop (𝓝 Ik) := by
  let g:=fun z=>shootingH b z*shootingG b H c η z
  have hcg : ContinuousOn g (Icc a n) := by
    intro z hz
    have hz' : 0<z ∧ z<b := ⟨lt_of_lt_of_le ha hz.1,lt_of_le_of_lt hz.2 hnb⟩
    have hh : ContinuousAt (shootingH b) z :=
      continuous_id.continuousAt.div (continuous_const.sub continuous_id).continuousAt (sub_ne_zero.mpr hz'.2.ne')
    have hnum : ContinuousAt (activeF b H c) z := by unfold activeF; fun_prop
    have hden : ContinuousAt (fun m:ℝ=>η*M m*(b-m)) z := by unfold M; fun_prop
    have hg : ContinuousAt (shootingG b H c η) z := hnum.div hden (by
      unfold M
      exact (mul_pos (mul_pos hη (mul_pos hz'.1 (sub_pos.mpr (lt_trans hz'.2 hb.2)))) (sub_pos.mpr hz'.2)).ne')
    exact (hh.mul hg).continuousWithinAt
  obtain ⟨z,hz,hMax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc a n).Nonempty from ⟨a,⟨le_rfl,han⟩⟩) hcg.abs
  let C:=|g z|
  let δ:=(shootingK0 b-k)/b
  let f:=fun t=>E t*g (m t)
  have hc : ∀ t≥0,ContinuousOn f (uIcc 0 t) := by
    intro t ht
    have hcE : ContinuousOn E (uIcc 0 t) := fun z hz=>(hEd z (by rw [uIcc_of_le ht] at hz; exact hz.1)).continuousAt.continuousWithinAt
    exact hcE.mul (hcg.comp hcm.continuousOn (fun u hu=>hm u (by rw [uIcc_of_le ht] at hu; exact hu.1)))
  have hE := shooting_factor_exponential_bound E m b k hb.1 hk
    (fun t ht=>⟨hEpos t ht,le_trans ha.le (hm t ht).1,lt_of_le_of_lt (hm t ht).2 hnb⟩) hE0 hEd
  have hbound : ∀ t≥0,|f t|≤C*Real.exp (-δ*t) := by
    intro t ht
    unfold f
    rw [abs_mul,abs_of_pos (hEpos t ht),mul_comm]
    have hh : E t≤Real.exp (-δ*t) := by convert hE t ht using 1; unfold δ; rw [neg_div]
    exact mul_le_mul (hMax (hm t ht)) hh (hEpos t ht).le (abs_nonneg _)
  obtain ⟨Ik,hlim⟩ := exponential_dominated_signed_integral f C δ (abs_nonneg _) (div_pos (sub_pos.mpr hk) hb.1) hc hbound
  refine ⟨Ik,?_⟩
  apply hlim.congr
  intro t
  apply intervalIntegral.integral_congr
  intro u hu
  unfold f g
  ring

end
end ViramelisIV
#print axioms ViramelisIV.shooting_curvature_integral_exists
