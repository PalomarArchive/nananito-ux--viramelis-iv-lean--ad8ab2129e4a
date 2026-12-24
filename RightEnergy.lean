module
public import RightLyapunov

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem right_deriv_continuous_upgrade (f g : ℝ→ℝ) (s t : ℝ)
    (hst : s<t) (hf : ContinuousOn f (Ici s)) (hg : Continuous g)
    (hd : ∀ u>s,HasDerivWithinAt f (g u) (Ioi u) u) :
    HasDerivAt f (g t) t := by
  let G:=fun u=>f s+∫ z in s..u,g z
  have he (u : ℝ) (hu : s≤u) : G u=f u := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu
      (hf.mono (fun z hz=>hz.1)) (fun z hz=>hd z hz.1) (hg.intervalIntegrable s u)
    unfold G
    linarith
  have hI := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable s t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hG : HasDerivAt G (g t) t := hI.const_add (f s)
  apply hG.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hst] with u hu
  exact (he u hu.le).symm

theorem right_active_energy_derivative (x m : ℝ→ℝ) (t b H c k η p r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hx : 0<x t ∧ x t<1)
    (hm : 0<m t ∧ m t<1) (hmb : m t≠b)
    (hxd : HasDerivWithinAt x (activeXVel b H c (x t) (m t)) (Ioi t) t)
    (hmd : HasDerivWithinAt m (activeMVel b η k (x t) (m t)) (Ioi t) t) :
    HasDerivWithinAt (fun z=>activeEnergy b r p η (x z) (m z))
      ((x t-p)*activeF b H c r+(nullcline b k (m t)-p)*(activeF b H c (m t)-activeF b H c r)) (Ioi t) t := by
  have h1 := (entropy_deriv p (x t) hx).comp_hasDerivWithinAt t hxd
  have h2 := (strip_potential_deriv b H c η (m t) r hb hη.ne' hm hmb).comp_hasDerivWithinAt t hmd
  have h := (h1.add h2).sub_const (stripPotential b r η r)
  convert h using 1
  · rfl
  · have hm0 : M (m t)≠0 := by unfold M; exact (mul_pos hm.1 (sub_pos.mpr hm.2)).ne'
    have hx0 : X (x t)≠0 := by unfold X; exact (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
    rw [← active_lyapunov_algebra b H c k (x t) (m t) p r hmb]
    unfold activeXVel activeMVel
    field_simp [hη.ne',hm0,hx0,sub_ne_zero.mpr hmb]
    ring

theorem right_wall_energy_derivative (x m : ℝ→ℝ) (t a b H c k η r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (ha : 0<a ∧ a<r) (hr : r<b)
    (hx : 0<x t ∧ x t<1) (hm : m t=a)
    (hxd : HasDerivWithinAt x (activeXVel b H c (x t) (m t)) (Ioi t) t)
    (hmd : HasDerivWithinAt m 0 (Ioi t) t) :
    HasDerivWithinAt (fun z=>activeEnergy b r (nullcline b k r) η (x z) (m z))
      ((x t-nullcline b k r)*activeF b H c a) (Ioi t) t := by
  have h1 := (entropy_deriv (nullcline b k r) (x t) hx).comp_hasDerivWithinAt t hxd
  have h2 := (strip_potential_deriv b H c η (m t) r hb hη.ne'
      (by rw [hm]; exact ⟨ha.1,by linarith [ha.2,hr,hb.2]⟩) (by rw [hm]; linarith [ha.2,hr])).comp_hasDerivWithinAt t hmd
  have h := (h1.add h2).sub_const (stripPotential b r η r)
  convert h using 1
  · rfl
  · have hx0 : X (x t)≠0 := by unfold X; exact (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
    simp only [activeXVel,mul_zero,add_zero,hm]
    field_simp [hx0]

end
end ViramelisIV
#print axioms ViramelisIV.right_deriv_continuous_upgrade
#print axioms ViramelisIV.right_active_energy_derivative
#print axioms ViramelisIV.right_wall_energy_derivative
