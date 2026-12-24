module
public import UpperConfinedM
public import UpperBelowRoot

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem upper_repelling_no_exit_limit (x m : ℝ→ℝ) (s a b H c k η u n : ℝ)
    (hb : 0<b ∧ b<1) (hu : b<u ∧ u<1) (hn : b<n ∧ n<u) (hη : 0<η) (hk : 0<k ∧ k<1)
    (hd : 1/2-k*b<0) (hf : activeF b H c u=0)
    (hab : 2*b=1+a) (hN : (1-k)*n=a/2)
    (hp : 0<nullcline b k u ∧ nullcline b k u<1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hno : ∀ t≥s,b<m t)
    (hstart : x s≠nullcline b k u ∨ m s≠u) :
    Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 n) := by
  let p:=nullcline b k u
  have hV := active_repelling_energy_diverges x m s b H c η k u hb hη ⟨lt_trans hb.1 hu.1,hu.2⟩ hp hf
    (Or.inr ⟨hu.1,hd,hno⟩) hstate hxd hmd hstart
  obtain ⟨r,hr,haway⟩:=upper_no_exit_away_from_b x m s b k η hb hη hk.1 hd hstate hmd hno
  obtain ⟨T,hT,hbelow⟩:=upper_no_exit_eventually_below_root x m s b H c k η u hb hu hη hk.1 hd hf hp hstate hxd hmd hno hV
  have hE := upper_confined_entropy_diverges x m T b u p η r u hb hη hr.1 hu.2
    (fun t ht=>⟨(haway t (le_trans hT ht)).le,hbelow t ht⟩) hV
  have hcx : ContinuousOn x (Ici T) := fun t ht=>(hxd t (le_trans hT ht)).continuousAt.continuousWithinAt
  have hx := entropy_diverges_boundary_limit x T p hp hcx (fun t ht=>(hstate t (le_trans hT ht)).1) hE
  have hzero : ¬Tendsto x atTop (𝓝 0) := by
    intro hx0
    let d:=(k*b-1/2)/2
    let U:=(u+1)/2
    let D:=η*b*(1-U)*d
    let τ:=2/D
    let L:=|H|+|c|+1
    let ε:=d*Real.exp (-L*τ)
    have hε : 0<ε := mul_pos (by unfold d; linarith) (Real.exp_pos _)
    obtain ⟨S,hS⟩:=eventually_atTop.1 ((tendsto_order.mp hx0).2 ε hε)
    let t:=max T S
    have ht : T≤t := le_max_left _ _
    have hts : s≤t := le_trans hT ht
    obtain ⟨v,hv,hv'⟩:=upper_small_x_forces_exit_explicit x m t b H c k η u hb hu hη hk.1 hd
      (fun z hz=>hstate z (le_trans hts hz)) (fun z hz=>hxd z (le_trans hts hz)) (fun z hz=>hmd z (le_trans hts hz))
      (hbelow t ht) (hS t (le_max_right _ _))
    exact (not_le_of_gt (hno v (le_trans hts hv))) hv'
  have hx1 := hx.resolve_left hzero
  exact ⟨hx1,upper_confined_m_limit_one x m T a b r u n k η hb hr.1 hu.2 hn hk.2 hη hab hN
    (fun t ht=>⟨(hstate t (le_trans hT ht)).1,(haway t (le_trans hT ht)).le,hbelow t ht⟩)
    (fun t ht=>hmd t (le_trans hT ht)) hx1⟩

end
end ViramelisIV
#print axioms ViramelisIV.upper_repelling_no_exit_limit
