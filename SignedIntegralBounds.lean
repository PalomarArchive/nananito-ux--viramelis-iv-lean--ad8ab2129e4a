module
public import ShootingIntegralBounds

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem exponential_dominated_signed_integral (f : ℝ→ℝ) (C δ : ℝ)
    (hC : 0≤C) (hδ : 0<δ)
    (hc : ∀ t≥0,ContinuousOn f (uIcc 0 t))
    (hf : ∀ t≥0,|f t|≤C*Real.exp (-δ*t)) :
    ∃ I,Tendsto (fun t=>∫ u in 0..t,f u) atTop (𝓝 I) := by
  let p:=fun t=>max (f t) 0
  let q:=fun t=>max (-f t) 0
  have hmax : Continuous (fun x:ℝ=>max x 0) := continuous_id.max continuous_const
  have hp : ∀ t≥0,ContinuousOn p (uIcc 0 t) := fun t ht=>hmax.comp_continuousOn (hc t ht)
  have hq : ∀ t≥0,ContinuousOn q (uIcc 0 t) := fun t ht=>hmax.comp_continuousOn (hc t ht).neg
  have hpB : ∀ t≥0,0≤p t ∧ p t≤C*Real.exp (-δ*t) := by
    intro t ht
    exact ⟨le_max_right _ _,max_le (le_trans (le_abs_self _) (hf t ht)) (mul_nonneg hC (Real.exp_pos _).le)⟩
  have hqB : ∀ t≥0,0≤q t ∧ q t≤C*Real.exp (-δ*t) := by
    intro t ht
    exact ⟨le_max_right _ _,max_le (le_trans (neg_le_abs _) (hf t ht)) (mul_nonneg hC (Real.exp_pos _).le)⟩
  obtain ⟨P,_,_,hpL⟩ := exponential_dominated_improper_integral p C δ hC hδ
    (fun t ht=>(hp t ht).intervalIntegrable) hpB
  obtain ⟨Q,_,_,hqL⟩ := exponential_dominated_improper_integral q C δ hC hδ
    (fun t ht=>(hq t ht).intervalIntegrable) hqB
  refine ⟨P-Q,?_⟩
  apply (hpL.sub hqL).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have he : f=fun z=>p z-q z := by
    funext z
    unfold p q
    rcases le_total 0 (f z) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [he,intervalIntegral.integral_sub (hp t ht).intervalIntegrable (hq t ht).intervalIntegrable]

end
end ViramelisIV
#print axioms ViramelisIV.exponential_dominated_signed_integral
