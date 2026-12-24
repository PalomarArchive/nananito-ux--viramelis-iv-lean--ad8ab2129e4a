module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JointPhysicalFiniteMatch
public import CriticalGraphAgreement
public import JointCriticalContinuity

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_critical_section_root (Y : ShootingFullParams→ℝ→ℝ) (W : ShootingFullParams→ℝ→(ℝ×ℝ))
    (p : ShootingFullParams) (ε S A N d : ℝ)
    (hq : 1/2<p.1) (hq1 : p.1<1) (hc : 0<p.2.1) (hH : p.2.1<height p.1) (hη : 0<p.2.2.1)
    (hk : p.2.2.2=shootingCriticalParameter p.1 p.2.1 p.2.2.1)
    (hS : 0<S) (hA : 0<A) (hAa : A<leftThreshold p.1) (hnN : fullGraphN p<N) (hNb : N<center p.1)
    (hinit : W p 0=jointFullShootingInitial p)
    (hphys : ∀ t∈Icc 0 S,W p t∈Ioo (0:ℝ) 1 ×ˢ Ioo A N ∧ HasDerivAt (W p) (jointFullShootingField (p,W p t)) t)
    (hms : fullGraphL p<(W p S).2) (hu : 1-(W p S).1<d)
    (hGlim : Tendsto (fullPhysicalGraph Y ε p) (𝓝[>] 0) (𝓝 (fullGraphN p)))
    (hG : ∀ u∈Ioo 0 d,fullGraphL p<fullPhysicalGraph Y ε p u ∧ fullPhysicalGraph Y ε p u<fullGraphN p ∧
        HasDerivAt (fullPhysicalGraph Y ε p)
        (-(shootingF (center p.1) p.2.2.2 (fullPhysicalGraph Y ε p u)-(1-u))/
         (X (1-u)*shootingG (center p.1) (height p.1) p.2.1 p.2.2.1 (fullPhysicalGraph Y ε p u))) u) :
    jointFullSeparation Y (fun p=>W p S) ε p=0 := by
  let a:=leftThreshold p.1
  let b:=center p.1
  let l:=fullGraphL p
  let n:=fullGraphN p
  let H:=height p.1
  let c:=p.2.1
  let η:=p.2.2.1
  let k:=p.2.2.2
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have ha0 : 0<a := by unfold a leftThreshold; linarith
  have hab : 2*b=1+a := by unfold a b leftThreshold center; ring
  obtain ⟨hl1,hl2,_,_⟩:=roots_order p.1 c hq hq1.le hc hH
  have ha : 0<a ∧ a<l := ⟨ha0,hl1⟩
  have hf : activeF b H c l=0 := (root_zero p.1 c hH.le).1
  have hcrit : criticalConnectionAt a b l H c η k := by
    change criticalConnectionAt _ _ _ _ _ _ p.2.2.2
    rw [hk]
    exact (shooting_critical_parameter_spec p.1 c η hq hq1 hc hH hη).1
  obtain ⟨hk0,x,m,hcx,hcm,hstart,hxin,hinside,hxd,hmd,hw,hxlim,hmlim⟩:=hcrit
  have geom:=shooting_parameter_geometry a b l k ha hl2 hb.2 hab hk0
  have hln : l<n := geom.2.2.2.2.2.1
  have hnB : n<b := geom.2.2.2.2.2.2.1
  have hFn : shootingF b k n=1 := geom.2.2.2.2.2.2.2.1
  have hFa : 0<shootingF b k a := lt_trans (by linarith [geom.1]) geom.2.2.2.2.2.2.2.2.1
  have hFl : shootingF b k l<1 := by
    rw [←hFn]
    exact shooting_F_strictMono b k hb.1 hk0.2 ⟨lt_trans ha0 hl1,hl2⟩
      ⟨lt_trans (lt_trans ha0 hl1) hln,hnB⟩ hln
  have hstate (t : ℝ) (ht : 0≤t) : (0<x t ∧ x t<1) ∧ m t∈Icc a n := by
    refine ⟨hxin t ht,?_⟩
    rcases eq_or_lt_of_le ht with h|h
    · rw [←h,hstart.1]; exact ⟨le_rfl,(lt_trans hl1 hln).le⟩
    · exact Ioo_subset_Icc_self (hinside t h)
  let V:=fun t=>(x t,m t)
  have hCD : ∀ z∈Icc (0:ℝ) 1 ×ˢ Icc A N,ContDiffAt ℝ 1 jointFullShootingField (p,z) :=
    fun z hz=>(joint_full_shooting_field_smooth (p,z) hb hη ⟨lt_of_lt_of_le hA hz.2.1,lt_of_le_of_lt hz.2.2 hNb⟩).of_le (by norm_num)
  have hY' : ∀ t∈Icc 0 S,W p t∈Icc (0:ℝ) 1 ×ˢ Icc A N ∧ HasDerivAt (W p) (jointFullShootingField (p,W p t)) t := by
    intro t ht
    have hh:=hphys t ht
    exact ⟨⟨Ioo_subset_Icc_self hh.1.1,Ioo_subset_Icc_self hh.1.2⟩,hh.2⟩
  have hV : ∀ t∈Icc 0 S,V t∈Icc (0:ℝ) 1 ×ˢ Icc A N ∧ HasDerivAt V (jointFullShootingField (p,V t)) t := by
    intro t ht
    have hh:=hstate t ht.1
    exact ⟨⟨⟨hh.1.1.le,hh.1.2.le⟩,⟨hAa.le.trans hh.2.1,hh.2.2.trans hnN.le⟩⟩,(hxd t ht.1).prodMk (hmd t ht.1)⟩
  have h0 : W p 0=V 0 := by rw [hinit]; exact Prod.ext hstart.2.symm hstart.1.symm
  have hAN : A≤N := by linarith [hAa,hl1,hln,hnN]
  have hmatch := joint_physical_finite_match jointFullShootingField p A N S (W p) V hAN hCD hY' hV h0 S ⟨hS.le,le_rfl⟩
  have hmS : l<m S := by rw [hmatch] at hms; exact hms
  have huS : 1-x S<d := by rw [hmatch] at hu; exact hu
  have he := critical_connection_agrees_with_local_graph x m (fullPhysicalGraph Y ε p) S a b l n H c k η d
    hb ha ⟨hln,hnB⟩ hη hk0.2 hf hFn hFa hFl hS hstart hcm hstate hinside hxd hmd hmS huS hGlim hG hxlim hmlim
  change fullPhysicalGraph Y ε p (1-(W p S).1)-(W p S).2=0
  rw [hmatch]
  change fullPhysicalGraph Y ε p (1-x S)-m S=0
  rw [←he,sub_self]

end
end ViramelisIV
#print axioms ViramelisIV.joint_critical_section_root
