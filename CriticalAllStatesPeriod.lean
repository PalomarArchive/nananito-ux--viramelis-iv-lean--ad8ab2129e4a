module
public import CriticalUpperReach
public import CriticalLowerReach
public import ActivePeriodicFromLate

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem critical_upper_all_states_periodic (x m : ℝ→ℝ) (b r H c k η : ℝ)
    (hb : 0<b ∧ b<1) (hr : b<r ∧ r<1)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0)
    (hstart : b<m 0 ∧ 0<activeEnergy b r k η (x 0) (m 0))
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hcx : Continuous x) (hcm : Continuous m) :
    ∃ P>0,∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t := by
  let V:=activeEnergy b r k η (x 0) (m 0)
  obtain ⟨z,hz,_⟩ := upper_potential_right_level b r η (V+stripPotential b r η r) hb hr hη (by unfold V; linarith [hstart.2])
  have he : V=stripPotential b r η z-stripPotential b r η r := by linarith [hz.2]
  obtain ⟨T,hT,hxT,hmT⟩ := critical_active_upper_reaches_section x m 0 z b r H c k η hb ⟨hr.1,hz.1⟩ hk hη hd hf
    ⟨hstart.1,he⟩ hstate hxd hmd hcx hcm
  obtain ⟨R,hR,hxR,hmR⟩ := critical_active_upper_returns x m T z b r H c k η hb ⟨hr.1,hz.1⟩ hk hη hd hf
    ⟨hxT,hmT⟩ (fun t ht=>hstate t (le_trans hT.le ht)) (fun t ht=>hxd t (le_trans hT.le ht))
    (fun t ht=>hmd t (le_trans hT.le ht)) hcx hcm
  let P:=R-T
  have hP : 0<P := sub_pos.mpr hR
  have hTR : T+P=R := by unfold P; ring
  refine ⟨P,hP,active_periodic_from_late_return x m P T b H c k η hP hT.le ?_ hcx hcm hstate hxd hmd⟩
  rw [hTR,hxR,hmR,hxT,hmT]
  exact ⟨rfl,rfl⟩

theorem critical_lower_all_states_periodic (x m : ℝ→ℝ) (a b r H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<r) (hr : r<b)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0)
    (hstart : m 0<b ∧ 0<activeEnergy b r k η (x 0) (m 0) ∧
      activeEnergy b r k η (x 0) (m 0)≤stripPotential b r η a-stripPotential b r η r)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hcx : Continuous x) (hcm : Continuous m) :
    ∃ P>0,(∀ t≥0,a≤m t) ∧ ∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t := by
  let V:=activeEnergy b r k η (x 0) (m 0)
  have hz : ∃ z, a≤z ∧ z<r ∧ V=stripPotential b r η z-stripPotential b r η r := by
    rcases eq_or_lt_of_le hstart.2.2 with he|hl
    · exact ⟨a,le_rfl,ha.2,he⟩
    · obtain ⟨z,hz,_⟩ := lower_potential_left_level_below_wall a b r η (V+stripPotential b r η r) hb hη ha hr
        ⟨by linarith [hstart.2.1],by linarith⟩
      exact ⟨z,hz.1.1.le,hz.1.2,by linarith [hz.2]⟩
  obtain ⟨z,hza,hzr,he⟩ := hz
  have hz0 : 0<z ∧ z<r := ⟨lt_of_lt_of_le ha.1 hza,hzr⟩
  obtain ⟨n,d,_,_,_,hcomp,_⟩ := critical_active_lower_compact_at_energy x m 0 z b r H c k η hb hz0 hr hk hη hd hf
    ⟨hstart.1,he⟩ hstate hxd hmd hcm
  obtain ⟨T,hT,hxT,hmT⟩ := critical_active_lower_reaches_section x m 0 z b r H c k η hb hz0 hr hk hη hd hf
    ⟨hstart.1,he⟩ hstate hxd hmd hcx hcm
  obtain ⟨R,hR,hxR,hmR⟩ := critical_active_lower_returns x m T z b r H c k η hb hz0 hr hk hη hd hf
    ⟨hxT,hmT⟩ (fun t ht=>hstate t (le_trans hT.le ht)) (fun t ht=>hxd t (le_trans hT.le ht))
    (fun t ht=>hmd t (le_trans hT.le ht)) hcx hcm
  let P:=R-T
  have hP : 0<P := sub_pos.mpr hR
  have hTR : T+P=R := by unfold P; ring
  refine ⟨P,hP,fun t ht=>le_trans hza (hcomp t ht).1,
    active_periodic_from_late_return x m P T b H c k η hP hT.le ?_ hcx hcm hstate hxd hmd⟩
  rw [hTR,hxR,hmR,hxT,hmT]
  exact ⟨rfl,rfl⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_upper_all_states_periodic
#print axioms ViramelisIV.critical_lower_all_states_periodic