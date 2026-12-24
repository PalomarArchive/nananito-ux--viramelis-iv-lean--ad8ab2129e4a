module
public import CriticalSmallPeriod

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem critical_upper_small_period_exists (b r H c k η ε:ℝ)
    (hb:0<b ∧ b<1) (hr:b<r ∧ r<1) (hk:0<k ∧ k<1) (hη:0<η)
    (hd:1/2-k*b=0) (hf:activeF b H c r=0) (he:0<ε) :
    ∃ δ>0,∀ V∈Ioo (0:ℝ) δ,∃ (P:ℝ) (x m:ℝ→ℝ),0<P ∧
      (∀ t≥0,(0<x t ∧ x t<1) ∧ b<m t ∧ m t<1) ∧
      (∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t) ∧
      (∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t) ∧
      (∀ t∈Ioo (0:ℝ) P,¬ (x t=x 0 ∧ m t=m 0)) ∧
      (∀ t≥0,activeEnergy b r k η (x t) (m t)=V) ∧
      |P-2*Real.pi/criticalFrequency b r k η|<ε := by
  obtain ⟨δ,hδ,hh⟩:=critical_period_small_energy b r H c k η ε hb ⟨lt_trans hb.1 hr.1,hr.2⟩ hr.1.ne' hk hη hd hf he
  refine ⟨δ,hδ,?_⟩
  intro V hV
  obtain ⟨z,hz,_⟩:=upper_potential_right_level b r η (V+stripPotential b r η r) hb hr hη (by linarith [hV.1])
  obtain ⟨x,m,hx,hm,hstate,hxd,hmd,hcx,hcm⟩:=active_global_interior_exists b H c η k k z hk
    ⟨lt_trans hb.1 (lt_trans hr.1 hz.1.1),hz.1.2⟩
  obtain ⟨n,d,hbn,hnr,hpos,hcompact,hE⟩:=critical_active_upper_compact x m 0 z b r H c k η hb
    ⟨hr.1,hz.1⟩ hk hη hd hf ⟨hx,hm⟩ hstate hxd hmd hcm
  have hEall:∀ t≥0,activeEnergy b r k η (x t) (m t)=V := by
    intro t ht
    rw [hE t ht,hz.2]; ring
  obtain ⟨P,hP,hxP,hmP,hfirst,hclose⟩:=hh x m 0 z hx hm (by simpa [hr.1] using hz.1.1)
    (by rw [hEall 0 le_rfl]; exact hV.2)
    (fun t ht=>⟨(hstate t ht).1,(hstate t ht).2,Or.inl ⟨hr.1,lt_of_lt_of_le hbn (hcompact t ht).1⟩⟩)
    hxd hmd hcx hcm
  exact ⟨P,x,m,hP,fun t ht=>⟨(hstate t ht).1,lt_of_lt_of_le hbn (hcompact t ht).1,(hstate t ht).2.2⟩,
    hxd,hmd,active_return_implies_periodic x m P b H c k η hP ⟨hxP,hmP⟩ hcx hcm hstate hxd hmd,
    hfirst,hEall,by simpa only [sub_zero] using hclose⟩

theorem critical_lower_small_period_exists (a b r H c k η ε:ℝ)
    (hb:0<b ∧ b<1) (ha:0<a ∧ a<r) (hr:r<b) (hk:0<k ∧ k<1) (hη:0<η)
    (hd:1/2-k*b=0) (hf:activeF b H c r=0) (he:0<ε) :
    ∃ δ>0,∀ V∈Ioo (0:ℝ) δ,∃ (P:ℝ) (x m:ℝ→ℝ),0<P ∧
      (∀ t≥0,(0<x t ∧ x t<1) ∧ a<m t ∧ m t<b) ∧
      (∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t) ∧
      (∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t) ∧
      (∀ t∈Ioo (0:ℝ) P,¬ (x t=x 0 ∧ m t=m 0)) ∧
      (∀ t≥0,activeEnergy b r k η (x t) (m t)=V) ∧
      |P-2*Real.pi/criticalFrequency b r k η|<ε := by
  obtain ⟨δ,hδ,hh⟩:=critical_period_small_energy b r H c k η ε hb ⟨lt_trans ha.1 ha.2,lt_trans hr hb.2⟩ hr.ne hk hη hd hf he
  let W:=stripPotential b r η a-stripPotential b r η r
  have hW:0<W:=sub_pos.mpr (strip_potential_strict_min b H c η a r hb hη ⟨ha.1,by linarith [hb.2]⟩
    ⟨lt_trans ha.1 ha.2,lt_trans hr hb.2⟩ (Or.inr ⟨lt_trans ha.2 hr,hr⟩) ha.2.ne)
  refine ⟨min δ W,lt_min hδ hW,?_⟩
  intro V hV
  have hVδ:V<δ:=lt_of_lt_of_le hV.2 (min_le_left _ _)
  have hVW:V<W:=lt_of_lt_of_le hV.2 (min_le_right _ _)
  obtain ⟨z,hz,_⟩:=lower_potential_left_level_below_wall a b r η (V+stripPotential b r η r) hb hη ha hr
    ⟨by linarith [hV.1],by unfold W at hVW; linarith⟩
  have hz0:0<z ∧ z<r:=⟨lt_trans ha.1 hz.1.1,hz.1.2⟩
  obtain ⟨x,m,hx,hm,hstate,hxd,hmd,hcx,hcm⟩:=active_global_interior_exists b H c η k k z hk
    ⟨hz0.1,lt_trans hz0.2 (lt_trans hr hb.2)⟩
  obtain ⟨n,d,_,hnb,_,hcompact,hE⟩:=critical_active_lower_compact x m 0 z b r H c k η hb hz0 hr hk hη hd hf ⟨hx,hm⟩ hstate hxd hmd hcm
  have hEall:∀ t≥0,activeEnergy b r k η (x t) (m t)=V := by
    intro t ht
    rw [hE t ht,hz.2]; ring
  obtain ⟨P,hP,hxP,hmP,hfirst,hclose⟩:=hh x m 0 z hx hm
    (by simpa [not_lt.mpr hr.le] using hz.1.2)
    (by rw [hEall 0 le_rfl]; exact hVδ)
    (fun t ht=>⟨(hstate t ht).1,(hstate t ht).2,Or.inr ⟨hr,lt_of_le_of_lt (hcompact t ht).2.1 hnb⟩⟩)
    hxd hmd hcx hcm
  exact ⟨P,x,m,hP,fun t ht=>⟨(hstate t ht).1,lt_of_lt_of_le hz.1.1 (hcompact t ht).1,lt_of_le_of_lt (hcompact t ht).2.1 hnb⟩,
    hxd,hmd,active_return_implies_periodic x m P b H c k η hP ⟨hxP,hmP⟩ hcx hcm hstate hxd hmd,
    hfirst,hEall,by simpa only [sub_zero] using hclose⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_upper_small_period_exists
#print axioms ViramelisIV.critical_lower_small_period_exists
