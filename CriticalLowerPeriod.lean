module
public import CriticalUpperPeriod

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem critical_lower_energy_periodic_exists (V a b r H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<r) (hr : r<b) (hV : 0<V)
    (hWall : V<stripPotential b r η a-stripPotential b r η r)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0) :
    ∃ (P : ℝ) (x m : ℝ→ℝ),0<P ∧
      (∀ t≥0,(0<x t ∧ x t<1) ∧ a<m t ∧ m t<b) ∧
      (∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t) ∧
      (∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t) ∧
      (∀ t≥0,activeEnergy b r k η (x t) (m t)=V) := by
  obtain ⟨z,hz,_⟩ := lower_potential_left_level_below_wall a b r η (V+stripPotential b r η r) hb hη ha hr
    ⟨by linarith,by linarith⟩
  have hz0 : 0<z ∧ z<r := ⟨lt_trans ha.1 hz.1.1,hz.1.2⟩
  obtain ⟨x,m,hx,hm,hstate',hxd,hmd,hcx,hcm⟩ := active_global_interior_exists b H c η k k z hk ⟨hz0.1,lt_trans hz0.2 (lt_trans hr hb.2)⟩
  obtain ⟨n,d,_,hnb,_,hcompact,_⟩ := critical_active_lower_compact x m 0 z b r H c k η hb hz0 hr hk hη hd hf ⟨hx,hm⟩ hstate' hxd hmd hcm
  obtain ⟨P,hP,hxP,hmP⟩ := critical_active_lower_returns x m 0 z b r H c k η hb hz0 hr hk hη hd hf ⟨hx,hm⟩ hstate' hxd hmd hcx hcm
  have hstate (t : ℝ) (ht : 0≤t) : (0<x t ∧ x t<1) ∧ z≤m t ∧ m t<b :=
    ⟨(hstate' t ht).1,(hcompact t ht).1,lt_of_le_of_lt (hcompact t ht).2.1 hnb⟩
  refine ⟨P,x,m,hP,fun t ht=>⟨(hstate t ht).1,lt_of_lt_of_le hz.1.1 (hstate t ht).2.1,(hstate t ht).2.2⟩,
    hxd,hmd,active_return_implies_periodic x m P b H c k η hP ⟨hxP.trans hx.symm,hmP.trans hm.symm⟩ hcx hcm hstate' hxd hmd,?_⟩
  intro t ht
  have hE0 : activeEnergy b r k η (x 0) (m 0)=V := by
    rw [hx,hm,activeEnergy,entropy_self_zero,zero_add,hz.2]
    ring
  rcases eq_or_lt_of_le ht with he|he
  · rwa [←he]
  · have hh := active_critical_energy_constant x m 0 t b H c k η r hb hη hd hf he
      (fun u hu=>⟨(hstate' u hu.1).1,(hstate' u hu.1).2,(hstate u hu.1).2.2.ne⟩)
      (fun u hu=>hxd u hu.1) (fun u hu=>hmd u hu.1)
    exact hh.trans hE0

theorem critical_lower_wall_tangent_periodic_exists (a b r H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<r) (hr : r<b)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0) :
    ∃ (P : ℝ) (x m : ℝ→ℝ),0<P ∧ x 0=k ∧ m 0=a ∧
      (∀ t≥0,(0<x t ∧ x t<1) ∧ a≤m t ∧ m t<b) ∧
      (∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t) ∧
      (∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t) := by
  obtain ⟨x,m,hx,hm,hstate',hxd,hmd,hcx,hcm⟩ := active_global_interior_exists b H c η k k a hk ⟨ha.1,lt_trans ha.2 (lt_trans hr hb.2)⟩
  obtain ⟨n,d,_,hnb,_,hcompact,_⟩ := critical_active_lower_compact x m 0 a b r H c k η hb ha hr hk hη hd hf ⟨hx,hm⟩ hstate' hxd hmd hcm
  obtain ⟨P,hP,hxP,hmP⟩ := critical_active_lower_returns x m 0 a b r H c k η hb ha hr hk hη hd hf ⟨hx,hm⟩ hstate' hxd hmd hcx hcm
  have hstate (t : ℝ) (ht : 0≤t) : (0<x t ∧ x t<1) ∧ a≤m t ∧ m t<b :=
    ⟨(hstate' t ht).1,(hcompact t ht).1,lt_of_le_of_lt (hcompact t ht).2.1 hnb⟩
  exact ⟨P,x,m,hP,hx,hm,hstate,hxd,hmd,active_return_implies_periodic x m P b H c k η hP ⟨hxP.trans hx.symm,hmP.trans hm.symm⟩ hcx hcm hstate' hxd hmd⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_lower_energy_periodic_exists
#print axioms ViramelisIV.critical_lower_wall_tangent_periodic_exists