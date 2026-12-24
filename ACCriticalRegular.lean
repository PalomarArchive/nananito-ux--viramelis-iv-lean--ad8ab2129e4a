module
public import ACActiveSegmentMatch
public import CriticalAllStatesPeriod

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem active_above_wall_is_right (a b H c k η s : ℝ) (x m : ℝ→ℝ)
    (hab : a<b) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hcx : Continuous x) (hcm : Continuous m)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1) ∧ a≤m t)
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    interiorFilippovAfter a b c k η s x m (fun t=>activeB b k (x t) (m t)) := by
  refine ⟨hcx,hcm,fun t ht=>⟨(hstate t ht).1,(hstate t ht).2.1⟩,?_,?_,?_⟩
  · intro t ht
    rw [fullF_active a b H c (m t) hab2 hH (hstate t ht).2.2]
    exact (hxd t ht).hasDerivWithinAt
  · intro t ht
    exact (hmd t ht).hasDerivWithinAt
  · intro t ht
    have hh := hstate t ht
    refine ⟨fun h=>False.elim ((not_lt_of_ge hh.2.2) h),fun _=>rfl,?_⟩
    intro h
    refine ⟨le_rfl,?_⟩
    change activeB b k (x t) (m t) ≤ inactiveB k (m t)
    unfold activeB inactiveB
    rw [h]
    nlinarith [mul_nonneg hh.1.1.le (sub_nonneg.mpr hab.le)]

theorem critical_active_upper_never_cross (x m : ℝ→ℝ) (s b η k : ℝ)
    (hη : 0<η) (hk : 0≤k ∧ k≤1) (hd : 1/2-k*b=0)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) (hstart : b<m s) :
    ∀ t≥s,b<m t := by
  intro t ht
  by_contra hn
  push Not at hn
  obtain ⟨u,hu,hu'⟩:=intermediate_value_Icc' ht
    (fun z hz=>(hmd z hz.1).continuousAt.continuousWithinAt)
    (show b∈Icc (m t) (m s) from ⟨hn,hstart.le⟩)
  exact (critical_active_center_sides x m s b η k hη hk hd hstate hmd).2 u hu.1 hstart.ne' hu'

theorem critical_energy_zero_iff_center (b r k η x m : ℝ)
    (hb : 0<b ∧ b<1) (hr : 0<r ∧ r<1) (hk : 0<k ∧ k<1) (hη : 0<η)
    (hx : 0<x ∧ x<1) (hm : 0<m ∧ m<1)
    (hstrip : (b<m ∧ b<r) ∨ (m<b ∧ r<b)) :
    0≤activeEnergy b r k η x m ∧
      (activeEnergy b r k η x m=0 ↔ x=k ∧ m=r) := by
  have he : 0≤binaryEntropyGap k x := entropy_nonnegative k x ⟨hk.1.le,hk.2.le⟩ hx
  have hp : stripPotential b r η r≤stripPotential b r η m := by
    by_cases h : m=r
    · rw [h]
    · exact (strip_potential_strict_min b 0 0 η m r hb hη hm hr hstrip h).le
  constructor
  · unfold activeEnergy; linarith
  · constructor
    · intro h
      constructor
      · by_contra hn
        have hh := entropy_strict_min k x hk hx hn
        rw [entropy_self_zero] at hh
        unfold activeEnergy at h
        linarith
      · by_contra hn
        have hh := strip_potential_strict_min b 0 0 η m r hb hη hm hr hstrip hn
        unfold activeEnergy at h
        linarith
    · rintro ⟨rfl,rfl⟩
      simp only [activeEnergy,entropy_self_zero,zero_add,sub_self]

theorem ac_critical_upper_positive_energy (a b r H c k η : ℝ) (x m B : ℝ→ℝ)
    (ha : 0<a) (hab : a<b) (hb : 0<b ∧ b<1) (hr : b<r ∧ r<1)
    (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2) (hk : 0<k ∧ k<1)
    (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0)
    (hsol : interiorACFilippovAfter a b c k η 0 x m B)
    (hstart : b<m 0 ∧ 0<activeEnergy b r k η (x 0) (m 0)) :
    ∃ P>0,∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t := by
  obtain ⟨y,n,hy,hn,hstate,hyd,hnd,hcy,hcn⟩:=active_global_interior_exists b H c η k (x 0) (m 0) (hsol.1 0 le_rfl).1 (hsol.1 0 le_rfl).2
  have hInv := critical_active_upper_never_cross y n 0 b η k hη ⟨hk.1.le,hk.2.le⟩ hd hstate hnd (by rw [hn]; exact hstart.1)
  have href := active_above_wall_is_right a b H c k η 0 y n hab hab2 hH hcy hcn
    (fun t ht=>⟨(hstate t ht).1,(hstate t ht).2,(lt_trans hab (hInv t ht)).le⟩) hyd hnd
  have he := ac_matches_right_filippov a b c k η 0 x m B y n (fun t=>activeB b k (y t) (n t))
    ha hab hb hη hsol href hy.symm hn.symm
  obtain ⟨P,hP,hperiod⟩:=critical_upper_all_states_periodic y n b r H c k η hb hr hk hη hd hf
    (by rw [hy,hn]; exact hstart) hstate hyd hnd hcy hcn
  refine ⟨P,hP,?_⟩
  intro t ht
  have htP : 0≤t+P := add_nonneg ht hP.le
  exact ⟨(he (t+P) htP).1.trans ((hperiod t ht).1.trans (he t ht).1.symm),
    (he (t+P) htP).2.trans ((hperiod t ht).2.trans (he t ht).2.symm)⟩

theorem ac_critical_lower_regular_energy (a b r H c k η : ℝ) (x m B : ℝ→ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<r) (hr : r<b)
    (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2) (hk : 0<k ∧ k<1)
    (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0)
    (hsol : interiorACFilippovAfter a b c k η 0 x m B)
    (hstart : m 0<b ∧ 0<activeEnergy b r k η (x 0) (m 0) ∧
      activeEnergy b r k η (x 0) (m 0)≤stripPotential b r η a-stripPotential b r η r) :
    ∃ P>0,(∀ t≥0,a≤m t) ∧ ∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t := by
  obtain ⟨y,n,hy,hn,hstate,hyd,hnd,hcy,hcn⟩:=active_global_interior_exists b H c η k (x 0) (m 0) (hsol.1 0 le_rfl).1 (hsol.1 0 le_rfl).2
  obtain ⟨P,hP,hbound,hperiod⟩:=critical_lower_all_states_periodic y n a b r H c k η hb ha hr hk hη hd hf
    (by rw [hy,hn]; exact hstart) hstate hyd hnd hcy hcn
  have hab : a<b := lt_trans ha.2 hr
  have href := active_above_wall_is_right a b H c k η 0 y n hab hab2 hH hcy hcn
    (fun t ht=>⟨(hstate t ht).1,(hstate t ht).2,hbound t ht⟩) hyd hnd
  have he := ac_matches_right_filippov a b c k η 0 x m B y n (fun t=>activeB b k (y t) (n t))
    ha.1 hab hb hη hsol href hy.symm hn.symm
  refine ⟨P,hP,fun t ht=>by rw [(he t ht).2]; exact hbound t ht,?_⟩
  intro t ht
  have htP : 0≤t+P := add_nonneg ht hP.le
  exact ⟨(he (t+P) htP).1.trans ((hperiod t ht).1.trans (he t ht).1.symm),
    (he (t+P) htP).2.trans ((hperiod t ht).2.trans (he t ht).2.symm)⟩

end
end ViramelisIV
#print axioms ViramelisIV.active_above_wall_is_right
#print axioms ViramelisIV.critical_active_upper_never_cross
#print axioms ViramelisIV.critical_energy_zero_iff_center
#print axioms ViramelisIV.ac_critical_upper_positive_energy
#print axioms ViramelisIV.ac_critical_lower_regular_energy
