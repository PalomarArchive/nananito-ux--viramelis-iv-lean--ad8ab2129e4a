module
public import SlidingPeriodicOrbit
public import RobustReturnSegment
public import CriticalParameterLimit

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem shooting_above_threshold_sliding_solution (a b l H c η kstar k : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hab : 2*b=1+a)
    (hH : H=(1-b)^2/2) (hc : 0<c) (hη : 0<η) (hf : activeF b H c l=0)
    (hstar : criticalConnectionAt a b l H c η kstar)
    (hk : kstar<k ∧ k<shootingK0 b) :
    ∃ (P : ℝ) (x m B : ℝ→ℝ),slidingPeriodicSolution a b H c k η P x m B := by
  have hk' : k∈Ioo (shootingDl a l) (shootingK0 b) := ⟨lt_trans hstar.1.1 hk.1,hk.2⟩
  obtain ⟨hi,A,N,Z,hkhi,hsthi,hhi,hA,hAa,hnHi,hNb,hZ,_,hret⟩ :=
    critical_connection_global_outcomes a b l H c η kstar k hb ha hl hab hη hf hstar hk'
  have geomHi := shooting_parameter_geometry a b l hi ha hl hb.2 hab hhi
  have hlN : l<N := lt_trans geomHi.2.2.2.2.2.1 hnHi
  obtain ⟨T,hT,hcx,hcm,hstart,hmT,hxT,hstate,hmin,hxd,hmd⟩ :=
    robust_return_rescaled_segment Z A N a b l H c η hi k hb ⟨hA,hAa⟩ ha ⟨hlN,hNb⟩ hab hη hf hhi hnHi
      ⟨hk'.1,hkhi⟩ hZ (hret hk.1)
  have geom := shooting_parameter_geometry a b l k ha hl hb.2 hab hk'
  have hln : l<shootingN a k := geom.2.2.2.2.2.1
  have hnb : shootingN a k<b := geom.2.2.2.2.2.2.1
  have hFn : shootingF b k (shootingN a k)=1 := geom.2.2.2.2.2.2.2.1
  have hFa : 0<shootingF b k a := lt_trans (by linarith [geom.1]) geom.2.2.2.2.2.2.2.2.1
  have hkA : k<1/(2*a) := lt_trans hk.2 ((div_lt_div_iff₀ (show 0<2*b by linarith [hb.1]) (show 0<2*a by linarith [ha.1])).mpr (by linarith [ha.2,hl]))
  obtain ⟨U,xp,mp,hU,hxp,hmp,hstart',hmU,hxU,hstate',hmin',hxd',hmd'⟩ :=
    finite_return_in_physical_time (fun t=>(Z k t).1) (fun t=>(Z k t).2) a b (shootingN a k) H c k η T
      hb ⟨ha.1,lt_trans ha.2 hln⟩ hnb hη hk.2 hFn hFa hT hcx hcm hstart ⟨hmT,hxT⟩ hstate hmin hxd hmd
  obtain ⟨P,x,m,B,hP,_⟩ := returning_segment_sliding_periodic xp mp a b (shootingN a k) H c k η U hb
    ⟨ha.1,lt_trans ha.2 hln⟩ hnb hab hH hc hη hkA hU hxp hmp hstart' ⟨hmU,hxU⟩ hstate' hmin' hxd' hmd'
  exact ⟨P,x,m,B,hP⟩

theorem article_sliding_cycle_exists (q c η k : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingCriticalParameter q c η<k ∧ k<shootingK0 (center q)) :
    ∃ (P : ℝ) (x m B : ℝ→ℝ),slidingPeriodicSolution (leftThreshold q) (center q) (height q) c k η P x m B := by
  obtain ⟨hl1,hl2,_,_⟩ := roots_order q c hq hq1.le hc hH
  have hb : 0<center q ∧ center q<1 := by unfold center; constructor <;> linarith
  have ha : 0<leftThreshold q := by unfold leftThreshold; linarith
  have hab : 2*center q=1+leftThreshold q := by unfold center leftThreshold; ring
  have hH' : height q=(1-center q)^2/2 := by unfold center height; ring
  exact shooting_above_threshold_sliding_solution (leftThreshold q) (center q) (rootL q c) (height q) c η
    (shootingCriticalParameter q c η) k hb ⟨ha,hl1⟩ hl2 hab hH' hc hη (root_zero q c hH.le).1
    (shooting_critical_parameter_spec q c η hq hq1 hc hH hη).1 hk

end
end ViramelisIV
#print axioms ViramelisIV.shooting_above_threshold_sliding_solution
#print axioms ViramelisIV.article_sliding_cycle_exists
