module
public import ShootingIkPositive
public import ShootingCostIntegralExists

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_connection_integrals_positive (x m : ℝ→ℝ) (a b l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hab : 2*b=1+a)
    (hη : 0<η) (hf : activeF b H c l=0)
    (hk : k∈Ioo (shootingDl a l) (shootingK0 b))
    (hcx : Continuous x) (hcm : Continuous m)
    (hstart : m 0=a ∧ x 0=shootingF b k a)
    (hxin : ∀ t≥0,0<x t ∧ x t<1)
    (hmin : ∀ t>0,m t∈Ioo a (shootingN a k))
    (hxd : ∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (shootingW b k x m t) t)
    (hw : ∀ t>0,0<shootingW b k x m t)
    (hxlim : Tendsto x atTop (𝓝 1)) (hmlim : Tendsto m atTop (𝓝 (shootingN a k))) :
    ∃ (E : ℝ→ℝ) (Ik Ic : ℝ), E 0=1 ∧ (∀ t,0<E t) ∧
      (∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t) ∧ 0<Ik ∧ 0<Ic ∧
      Tendsto (fun t=>∫ u in 0..t,E u*shootingH b (m u)*shootingG b H c η (m u)) atTop (𝓝 Ik) ∧
      Tendsto (fun t=>∫ u in 0..t,E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) atTop (𝓝 Ic) := by
  let n:=shootingN a k
  have geom:=shooting_parameter_geometry a b l k ha hl hb.2 hab hk
  have hln : l<n := geom.2.2.2.2.2.1
  have hnb : n<b := geom.2.2.2.2.2.2.1
  have hFn : shootingF b k n=1 := geom.2.2.2.2.2.2.2.1
  have hFa : 0<shootingF b k a := lt_trans (by linarith [geom.1]) geom.2.2.2.2.2.2.2.2.1
  have hs : 1/2<x 0 ∧ x 0<1 := by rw [hstart.2]; exact ⟨lt_trans geom.1 geom.2.2.2.2.2.2.2.2.1,geom.2.2.2.2.2.2.2.2.2⟩
  have hstate : ∀ t≥0,m t∈Icc a n := by
    intro t ht
    rcases eq_or_lt_of_le ht with h|h
    · rw [←h,hstart.1]; exact ⟨le_rfl,(lt_trans ha.2 hln).le⟩
    · exact Ioo_subset_Icc_self (hmin t h)
  obtain ⟨E,hE0,hEp,hEd,hElim⟩ := shooting_integrating_factor_exists m a n b k hb.1 hk.2 ha.1 (lt_trans ha.2 hln).le hnb hcm hstate
  have hstart' : m 0=a ∧ x 0=(1/2-k*a)/(b-a) := by
    exact ⟨hstart.1,hstart.2.trans (shootingF_at_tangent a b k hb.1 (lt_trans ha.2 hl))⟩
  have hcancel := shooting_connection_integral_zero x m E 0 a b k H c η hb ⟨ha.1,lt_trans ha.2 hl⟩ hab hk.2 geom.2.2.2.1 hη hnb
    (fun t ht=>⟨hxin t ht,⟨lt_of_lt_of_le ha.1 (hstate t ht).1,lt_of_le_of_lt (hstate t ht).2 hnb⟩,hEp t⟩)
    hxd hmd hEd hstart' hxlim hmlim
  obtain ⟨Ik,hIk⟩ := shooting_curvature_integral_exists m E a n b H c k η hb ha.1 (lt_trans ha.2 hln).le hnb hk.2 hη hstate hcm hE0
    (fun t _=>hEp t) hEd
  have hIkPos := shooting_curvature_integral_strict_positive x m E a b l n H c k η Ik hb ha ⟨hln,hnb⟩ hk.2 geom.1 hs hη hf
    hcx hcm hstart.1 (fun t ht=>⟨hxin t ht,hstate t ht⟩) hxd hmd hw (fun t _=>hEp t) hEd hxlim hmlim hIk hcancel
  have hw0 : shootingW b k x m 0=0 := by unfold shootingW; rw [hstart.1,hstart.2,sub_self]
  obtain ⟨Ic,hIcPos,hIc⟩ := shooting_cost_integral_exists_positive x m E a n b k η hb ha.1 (lt_trans ha.2 hln).le hnb hk.2 hη
    (fun t ht=>⟨hxin t ht,hstate t ht⟩) hcx hcm hFn hFa hw hw0 hE0 (fun t _=>hEp t) hEd
  exact ⟨E,Ik,Ic,hE0,hEp,hEd,hIkPos,hIcPos,hIk,hIc⟩

end
end ViramelisIV
#print axioms ViramelisIV.shooting_connection_integrals_positive
