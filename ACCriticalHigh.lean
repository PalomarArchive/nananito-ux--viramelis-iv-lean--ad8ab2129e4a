module
public import ACCriticalRegular
public import ACWallToReference
public import CriticalWallReference

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem critical_tangent_global_right_reference (a b r H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<r) (hr : r<b)
    (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0) :
    ∃ (P : ℝ) (Y N C : ℝ→ℝ),0<P ∧ interiorFilippovAfter a b c k η 0 Y N C ∧
      Y 0=(1/2-k*a)/(b-a) ∧ N 0=a ∧ ∀ t≥0,Y (t+P)=Y t ∧ N (t+P)=N t := by
  obtain ⟨y,n,hy,hn,hstate,hyd,hnd,hcy,hcn⟩:=active_global_interior_exists b H c η k k a hk ⟨ha.1,lt_trans ha.2 (lt_trans hr hb.2)⟩
  have he : activeEnergy b r k η (y 0) (n 0)=stripPotential b r η a-stripPotential b r η r := by
    rw [hy,hn,activeEnergy,entropy_self_zero,zero_add]
  have hpos := critical_wall_level_positive a b r η hb hη ha hr
  obtain ⟨P,hP,hbound,hperiod⟩:=critical_lower_all_states_periodic y n a b r H c k η hb ha hr hk hη hd hf
    ⟨by rw [hn]; exact lt_trans ha.2 hr, by rw [he]; exact hpos,he.le⟩ hstate hyd hnd hcy hcn
  have href := active_above_wall_is_right a b H c k η 0 y n (lt_trans ha.2 hr) hab2 hH hcy hcn
    (fun t ht=>⟨(hstate t ht).1,(hstate t ht).2,hbound t ht⟩) hyd hnd
  have hY : y 0=(1/2-k*a)/(b-a) := by
    rw [hy]
    apply (eq_div_iff (sub_ne_zero.mpr (lt_trans ha.2 hr).ne')).mpr
    linarith
  exact ⟨P,y,n,fun t=>activeB b k (y t) (n t),hP,href,hY,hn,hperiod⟩

theorem ac_critical_lower_high_eventual_periodic (a b r H c k η : ℝ) (x m B : ℝ→ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<r) (hr : r<b)
    (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hc : 0<c) (hd : 1/2-k*b=0) (hf : activeF b H c r=0)
    (hsol : interiorACFilippovAfter a b c k η 0 x m B)
    (hstart : a<m 0 ∧ m 0<b ∧ stripPotential b r η a-stripPotential b r η r<activeEnergy b r k η (x 0) (m 0)) :
    ∃ T>0,∃ P>0,m T=a ∧ x T=k ∧ ∀ t≥T,x (t+P)=x t ∧ m (t+P)=m t := by
  obtain ⟨y,n,hy,hn,hstate,hyd,hnd,hcy,hcn⟩:=active_global_interior_exists b H c η k (x 0) (m 0) (hsol.1 0 le_rfl).1 (hsol.1 0 le_rfl).2
  obtain ⟨U,hU,hnU,hyU,hbefore⟩:=critical_lower_high_reference_wall y n a b r H c k η hb ha hr hk hη hd hf
    (by rw [hy,hn]; exact hstart) hstate hyd hnd hcy hcn
  have hab : a<b := lt_trans ha.2 hr
  have hstate' : ∀ t∈Icc 0 U,(0<y t ∧ y t<1) ∧ (0<n t ∧ n t<1) ∧ a≤n t := by
    intro t ht
    have hh := hstate t ht.1
    refine ⟨hh.1,hh.2,?_⟩
    rcases eq_or_lt_of_le ht.2 with he|hl
    · rw [he,hnU]
    · exact (hbefore t ⟨ht.1,hl⟩).le
  have hmatch := ac_matches_active_segment a b H c k η 0 U x m B y n ha.1 hab hb hη hU.le hab2 hH hsol hstate'
    hcy.continuousOn hcn.continuousOn (fun t ht=>hyd t ht.1) (fun t ht=>hnd t ht.1) ⟨hy.symm,hn.symm⟩
  have hmU : m U=a := (hmatch U ⟨hU.le,le_rfl⟩).2.trans hnU
  have hxU : k<x U := by rw [(hmatch U ⟨hU.le,le_rfl⟩).1]; exact hyU
  have hI : 0 < inactiveB k a := by
    unfold inactiveB
    nlinarith [mul_pos hk.1 (sub_pos.mpr hab)]
  have he : (1/2-k*a)/(b-a)=k := by
    apply (div_eq_iff (sub_ne_zero.mpr hab.ne')).mpr
    linarith
  obtain ⟨P,Y,N,C,hP,href,hY,hN,hperiod⟩:=critical_tangent_global_right_reference a b r H c k η hb ha hr hab2 hH hk hη hd hf
  obtain ⟨T,hT,hmT,hxT,hmatch'⟩:=ac_wall_to_right_reference a b c k η U Y N C x m B
    ⟨ha.1,lt_trans hab hb.2⟩ hab hb hη hc hI href hY hN
    (ac_filippov_after_mono a b c k η 0 U x m B hsol hU.le) hmU (by rw [he]; exact hxU.le)
  refine ⟨T,lt_of_lt_of_le hU hT,P,hP,hmT,hxT.trans he,?_⟩
  intro t ht
  have htp : T≤t+P := le_trans ht (le_add_of_nonneg_right hP.le)
  have hh:=hmatch' (t+P) htp
  rw [show t+P-T=t-T+P by ring] at hh
  have hh':=hperiod (t-T) (sub_nonneg.mpr ht)
  exact ⟨hh.1.trans (hh'.1.trans (hmatch' t ht).1.symm),hh.2.trans (hh'.2.trans (hmatch' t ht).2.symm)⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_tangent_global_right_reference
#print axioms ViramelisIV.ac_critical_lower_high_eventual_periodic
