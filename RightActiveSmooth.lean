module
public import CriticalAllStatesPeriod
public import FilippovSegmentMatch

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem right_derivative_continuous_becomes_deriv (f v : ℝ→ℝ) (s : ℝ)
    (hcf : Continuous f) (hcv : Continuous v)
    (hd : ∀ t≥s,HasDerivWithinAt f (v t) (Ioi t) t) :
    ∀ t>s,HasDerivAt f (v t) t := by
  let G:=fun t=>f s+∫ u in s..t,v u
  have he (t : ℝ) (ht : s≤t) : G t=f t := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcf.continuousOn
      (fun u hu=>hd u hu.1.le) (hcv.intervalIntegrable s t)
    unfold G
    linarith
  intro t ht
  have hG := (intervalIntegral.integral_hasDerivAt_right (hcv.intervalIntegrable s t)
    hcv.stronglyMeasurable.stronglyMeasurableAtFilter hcv.continuousAt).const_add (f s)
  have heq : f =ᶠ[𝓝 t] G := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact (he u hu.le).symm
  exact hG.congr_of_eventuallyEq heq

theorem no_wall_filippov_smooth (x m B : ℝ→ℝ) (s a b H c k η : ℝ)
    (hab : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hsol : interiorFilippovAfter a b c k η s x m B)
    (hnowall : ∀ t≥s,a<m t) :
    ∀ t>s,HasDerivAt x (activeXVel b H c (x t) (m t)) t ∧
      HasDerivAt m (activeMVel b η k (x t) (m t)) t := by
  obtain ⟨hcx,hcm,hstate,hxd,hmd,hB⟩:=hsol
  have hxC : Continuous (fun t=>activeXVel b H c (x t) (m t)) := by unfold activeXVel activeF X; fun_prop
  have hmC : Continuous (fun t=>activeMVel b η k (x t) (m t)) := by unfold activeMVel activeB M; fun_prop
  have hxd' : ∀ t≥s,HasDerivWithinAt x (activeXVel b H c (x t) (m t)) (Ioi t) t := by
    intro t ht
    have hh := hxd t ht
    rw [fullF_active a b H c (m t) hab hH (hnowall t ht).le] at hh
    exact hh
  have hmd' : ∀ t≥s,HasDerivWithinAt m (activeMVel b η k (x t) (m t)) (Ioi t) t := by
    intro t ht
    have hh := hmd t ht
    rw [(hB t ht).2.1 (hnowall t ht)] at hh
    exact hh
  intro t ht
  exact ⟨right_derivative_continuous_becomes_deriv x _ s hcx hxC hxd' t ht,
    right_derivative_continuous_becomes_deriv m _ s hcm hmC hmd' t ht⟩

end
end ViramelisIV
#print axioms ViramelisIV.right_derivative_continuous_becomes_deriv
#print axioms ViramelisIV.no_wall_filippov_smooth