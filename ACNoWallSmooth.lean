module
public import LowerRepellingPhysical

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_rhs_continuous_derivative (f v : ℝ→ℝ) (s T : ℝ)
    (hsT : s<T) (hf : AbsolutelyContinuousOnInterval f s T)
    (hv : ContinuousOn v (Icc s T))
    (hd : ∀ᵐ u ∂volume,u∈Icc s T → HasDerivAt f (v u) u) :
    ∀ t∈Ioo s T,HasDerivAt f (v t) t := by
  let w:=v ∘ clampReal s T
  have hw : Continuous w := by
    apply continuousOn_univ.mp
    apply hv.comp (clampReal_lipschitz s T).continuous.continuousOn
    intro u _
    exact clampReal_mem s T u hsT.le
  have hwe (u : ℝ) (hu : u∈Icc s T) : w u=v u := by
    change v (clampReal s T u)=v u
    rw [clampReal_eq s T u hu]
  let G:=fun t=>f s+∫ u in s..t,w u
  have he (t : ℝ) (ht : t∈Icc s T) : G t=f t := by
    have hu : uIcc s t⊆uIcc s T := by rw [uIcc_of_le ht.1,uIcc_of_le hsT.le]; exact Icc_subset_Icc_right ht.2
    have hf' := hf.mono hu
    have hI : (∫ u in s..t,w u)=∫ u in s..t,deriv f u := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hd] with u hu'
      intro hu0
      have hu1 : u∈Icc s T := by
        have h := uIoc_subset_uIcc hu0
        rw [uIcc_of_le ht.1] at h
        exact ⟨h.1,le_trans h.2 ht.2⟩
      rw [hwe u hu1,(hu' hu1).deriv]
    unfold G
    rw [hI,hf'.integral_deriv_eq_sub]
    ring
  intro t ht
  have hG := (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable s t)
    hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).const_add (f s)
  have heq : f =ᶠ[𝓝 t] G := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact (he u ⟨hu.1.le,hu.2.le⟩).symm
  rw [←hwe t ⟨ht.1.le,ht.2.le⟩]
  exact hG.congr_of_eventuallyEq heq

theorem ac_no_wall_smooth (x m B : ℝ→ℝ) (s a b H c k η : ℝ)
    (hab : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hnowall : ∀ t≥s,a<m t) :
    ∀ t>s,HasDerivAt x (activeXVel b H c (x t) (m t)) t ∧
      HasDerivAt m (activeMVel b η k (x t) (m t)) t := by
  intro t ht
  let T:=t+1
  have hT : s<T := by unfold T; linarith
  obtain ⟨hx,hm,hd⟩:=hsol.2 T hT.le
  have hcx : ContinuousOn x (Icc s T) := by simpa only [uIcc_of_le hT.le] using hx.continuousOn
  have hcm : ContinuousOn m (Icc s T) := by simpa only [uIcc_of_le hT.le] using hm.continuousOn
  have hxC : ContinuousOn (fun u=>activeXVel b H c (x u) (m u)) (Icc s T) := by unfold activeXVel activeF X; fun_prop
  have hmC : ContinuousOn (fun u=>activeMVel b η k (x u) (m u)) (Icc s T) := by unfold activeMVel activeB M; fun_prop
  have hd' : ∀ᵐ u ∂volume,u∈Icc s T →
      HasDerivAt x (activeXVel b H c (x u) (m u)) u ∧ HasDerivAt m (activeMVel b η k (x u) (m u)) u := by
    filter_upwards [hd] with u hu
    intro hsU
    obtain ⟨hxd,hmd,hB⟩:=hu hsU
    rw [fullF_active a b H c (m u) hab hH (hnowall u hsU.1).le] at hxd
    rw [hB.2.1 (hnowall u hsU.1)] at hmd
    exact ⟨hxd,hmd⟩
  have hxt := ac_rhs_continuous_derivative x _ s T hT hx hxC (by
    filter_upwards [hd'] with u hu; exact fun h=>(hu h).1)
  have hmt := ac_rhs_continuous_derivative m _ s T hT hm hmC (by
    filter_upwards [hd'] with u hu; exact fun h=>(hu h).2)
  have htT : t∈Ioo s T := ⟨ht,by unfold T; linarith⟩
  exact ⟨hxt t htT,hmt t htT⟩

end
end ViramelisIV
#print axioms ViramelisIV.ac_rhs_continuous_derivative
#print axioms ViramelisIV.ac_no_wall_smooth
