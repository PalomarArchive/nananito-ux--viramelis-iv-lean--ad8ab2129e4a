module
public import CriticalCostPathUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem finite_integral_continuous_of_local_bound (f : ℝ→ℝ→ℝ) (c C T : ℝ)
    (hT : 0≤T)
    (hnear : ∀ᶠ z in 𝓝 c,ContinuousOn (f z) (Icc 0 T) ∧ ∀ t∈Icc 0 T,|f z t|≤C)
    (hpoint : ∀ t∈Icc 0 T,Tendsto (fun z=>f z t) (𝓝 c) (𝓝 (f c t))) :
    ContinuousAt (fun z=>∫ u in 0..T,f z u) c := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>C)
  · filter_upwards [hnear] with z hz
    rw [uIoc_of_le hT]
    exact (hz.1.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hnear] with z hz
    apply ae_of_all
    intro t ht
    rw [uIoc_of_le hT] at ht
    simpa only [Real.norm_eq_abs] using hz.2 t (Ioc_subset_Icc_self ht)
  · exact continuous_const.intervalIntegrable _ _
  · apply ae_of_all
    intro t ht
    rw [uIoc_of_le hT] at ht
    exact hpoint t (Ioc_subset_Icc_self ht)

theorem shooting_factor_equals_integral (E m : ℝ→ℝ) (b k T : ℝ)
    (hT : 0≤T) (hmb : ∀ t∈Icc 0 T,m t<b) (hcm : ContinuousOn m (Icc 0 T))
    (hE0 : E 0=1) (hEpos : ∀ t∈Icc 0 T,0<E t)
    (hEd : ∀ t∈Icc 0 T,HasDerivAt E (-E t*shootingSlope b k (m t)) t) :
    E T=Real.exp (-(∫ u in 0..T,shootingSlope b k (m u))) := by
  let f:=fun t=>shootingSlope b k (m t)
  have hc : ContinuousOn f (Icc 0 T) := by
    unfold f shootingSlope
    exact continuousOn_const.div ((continuousOn_const.sub hcm).pow 2)
      (fun t ht=>by change (b-m t)^2≠0; exact pow_ne_zero _ (sub_ne_zero.mpr (hmb t ht).ne'))
  have hI : IntervalIntegrable f volume 0 T := by apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hT]
  have hder : ∀ t∈Icc 0 T,HasDerivAt (fun u=>Real.log (E u)) (-f t) t := by
    intro t ht
    have hh := (Real.hasDerivAt_log (hEpos t ht).ne').comp t (hEd t ht)
    convert hh using 1
    · rfl
    · unfold f
      field_simp [(hEpos t ht).ne']
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>hder t (by rwa [uIcc_of_le hT] at ht)) hI.neg
  rw [intervalIntegral.integral_neg,hE0,Real.log_one,sub_zero] at hi
  rw [hi,Real.exp_log (hEpos T ⟨hT,le_rfl⟩)]

theorem critical_cost_path_pointwise (x m : ℝ→ℝ→ℝ) (q c η t : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η) (ht : 0≤t)
    (hpath : ∀ z∈Ioo 0 (height q),criticalCostPath q z η (x z) (m z)) :
    ContinuousAt (fun z=>x z t) c ∧ ContinuousAt (fun z=>m z t) c := by
  have hh : ContinuousAt (fun z=>(x z t,m z t)) c := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hB⟩ := critical_cost_path_uniform x m q c η t hq hq1 hc hH hη ht hpath ε hε
    filter_upwards [Metric.ball_mem_nhds c hδ] with z hz
    exact hB z (by simpa only [Metric.mem_ball,Real.dist_eq] using hz) t ⟨ht,le_rfl⟩
  exact ⟨continuous_fst.continuousAt.comp hh,continuous_snd.continuousAt.comp hh⟩

end
end ViramelisIV
#print axioms ViramelisIV.finite_integral_continuous_of_local_bound
#print axioms ViramelisIV.shooting_factor_equals_integral
#print axioms ViramelisIV.critical_cost_path_pointwise