module
public import JointCriticalEventualRoot
public import JointCriticalTransverseGeom
public import ArticleCriticalDerivative

@[expose] public section


open Set Filter MeasureTheory Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 800000

theorem article_joint_critical_C1 (q c η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η) :
    ContDiffAt ℝ 1 jointCriticalParameter (q,c,η) := by
  let a:=leftThreshold q
  let b:=center q
  let l:=rootL q c
  let H:=height q
  let k:=shootingCriticalParameter q c η
  obtain ⟨hl1,hl2,_,_⟩ := roots_order q c hq hq1.le hc hH
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have ha : 0<a ∧ a<l := ⟨by unfold a leftThreshold; linarith,hl1⟩
  have hl : l<b := hl2
  have hab : 2*b=1+a := by unfold a b center leftThreshold; ring
  have hf : activeF b H c l=0 := (root_zero q c hH.le).1
  have hcrit0 : criticalConnectionAt a b l H c η k := (shooting_critical_parameter_spec q c η hq hq1 hc hH hη).1
  obtain ⟨hk,x,m,hcx,hcm,hstart,hxin,hinside,hxd,hmd,hw,hxlim,hmlim⟩ := hcrit0
  have geom := shooting_parameter_geometry a b l k ha hl hb.2 hab hk
  have hln : l<shootingN a k := geom.2.2.2.2.2.1
  have hnB : shootingN a k<b := geom.2.2.2.2.2.2.1
  have hk1 : k<1 := geom.2.2.2.1
  have hstate (t : ℝ) (ht : 0≤t) : (0<x t ∧ x t<1) ∧ m t∈Icc a (shootingN a k) := by
    refine ⟨hxin t ht,?_⟩
    rcases eq_or_lt_of_le ht with h|h
    · rw [←h,hstart.1]; exact ⟨le_rfl,(lt_trans ha.2 hln).le⟩
    · exact Ioo_subset_Icc_self (hinside t h)
  obtain ⟨E,Ik,Ic,hE0,hEp,hEd,hIk,hIc,hIkL,hIcL⟩ := shooting_connection_integrals_positive x m a b l H c k η hb ha hl hab
    hη hf hk hcx hcm hstart hxin hinside hxd hmd hw hxlim hmlim
  have hElim := shooting_factor_decay E m 0 b k hb.1 hk.2
    (fun t ht=>⟨hEp t,le_trans ha.1.le (hstate t ht).2.1,lt_of_le_of_lt (hstate t ht).2.2 hnB⟩) hEd
  have hM (t : ℝ) (ht : 0≤t) : 0<m t ∧ m t<b :=
    ⟨lt_of_lt_of_le ha.1 (hstate t ht).2.1,lt_of_le_of_lt (hstate t ht).2.2 hnB⟩
  have hIf (t : ℝ) (ht : 0≤t) : IntervalIntegrable (fun u=>E u*shootingH b (m u)*shootingG b H c η (m u)) volume 0 t := by
    have hEc : ContinuousOn E (Icc 0 t) := fun u hu=>(hEd u hu.1).continuousAt.continuousWithinAt
    have hHc : ContinuousOn (fun u=>shootingH b (m u)) (Icc 0 t) := fun u hu=>
      ((shootingH_derivative b (m u) (hM u hu.1).2.ne).continuousAt.comp hcm.continuousAt).continuousWithinAt
    have hGc : ContinuousOn (fun u=>shootingG b H c η (m u)) (Icc 0 t) := fun u hu=>
      ((shootingG_height_differentiable b H c η (m u) hb (hM u hu.1) hη).continuousAt.comp hcm.continuousAt).continuousWithinAt
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (hEc.mul hHc).mul hGc
  have hIg (t : ℝ) (ht : 0≤t) : IntervalIntegrable (fun u=>E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) volume 0 t := by
    have hEc : ContinuousOn E (Icc 0 t) := fun u hu=>(hEd u hu.1).continuousAt.continuousWithinAt
    have hFc : ContinuousOn (fun u=>shootingF b k (m u)) (Icc 0 t) := fun u hu=>
      ((shootingF_derivative b k (m u) (hM u hu.1).2.ne).continuousAt.comp hcm.continuousAt).continuousWithinAt
    have hden : ContinuousOn (fun u=>η*M (m u)*(b-m u)) (Icc 0 t) := by unfold M; fun_prop
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (hEc.mul (hFc.sub hcx.continuousOn)).div hden (fun u hu=>by
      unfold M
      exact (mul_pos (mul_pos hη (mul_pos (hM u hu.1).1 (sub_pos.mpr (lt_trans (hM u hu.1).2 hb.2))))
        (sub_pos.mpr (hM u hu.1).2)).ne')
  have hFn : shootingF b k (shootingN a k)=1 := geom.2.2.2.2.2.2.2.1
  let p0:CriticalParams:=(q,c,η)
  let P0:=criticalFullGraphPoint p0
  let n:=shootingN a k
  let y0:=1/(shootingSlope b k n+shootingG b H c η n)
  obtain ⟨Y,W,ε,S,ρ,r,L,R,K,A,N,hε,hε1,hS,hρ,hr,hry,hL,hα,hR,hK,hA,hAa,hnN,hNb,hCD,hD,hY,hLip,hinit,hphys,hWL,hmatchW,hmatch,hU0,hUε,hUtiny,hmS,hJ0,hJc,hJk,hpos⟩ :=
    joint_critical_local_separation_transverse_geometry q c η k Ik Ic x m E hq hq1 hη hk.2 hk1 ha ⟨hln,hnB⟩ hf hFn hcx hcm ⟨hstart.2,hstart.1⟩ hstate hxd hmd hw hxlim hmlim hEp hEd hElim hIf hIg hIkL hIcL hIk
  let J:=jointFullSeparation Y (fun p=>W p S) ε
  have he0 : P0=(q,c,η,k) := rfl
  have hms : fullGraphL P0<(W P0 S).2 := by rw [he0,hmatchW S ⟨hS.le,le_rfl⟩]; exact hmS
  have huε : 1-(W P0 S).1<ε := by rw [he0,hmatchW S ⟨hS.le,le_rfl⟩]; exact hUε
  have huTiny : 1-(W P0 S).1<(fullGraphN P0-fullGraphL P0)/(4*(y0+r)) := by
    rw [he0,hmatchW S ⟨hS.le,le_rfl⟩]
    exact hUtiny
  have hroot0 := joint_critical_eventual_section_root Y W p0 ε S ρ R (y0-r) (y0+r) K A N hq hq1 hc hH hη
    ⟨hε,hε1⟩ hS hρ hR (sub_pos.mpr hry) (by linarith) hK hA hAa hnN hNb hY hinit hphys hWL hms huε huTiny
  have hroot : ∀ᶠ p in 𝓝 p0,J (fullParamJoin (p,jointCriticalParameter p))=J (fullParamJoin (p0,k)) := by
    filter_upwards [hroot0] with p hp
    change J (criticalFullGraphPoint p)=0 at hp
    have hh : J (fullParamJoin (p0,k))=0 := hJ0
    rw [hh]
    exact hp
  have hC : ContinuousAt jointCriticalParameter p0 := joint_critical_parameter_continuous p0 hq hq1 hc hH hη
  exact full_parameter_implicit_root_C1 J jointCriticalParameter p0 k rfl hC hJc hpos.ne' hroot

def criticalParameterOpenDomain : Set CriticalParams :=
  {p | 1/2<p.1 ∧ p.1<1 ∧ 0<p.2.1 ∧ p.2.1<height p.1 ∧ 0<p.2.2}

theorem article_joint_critical_C1_on_domain :
    ContDiffOn ℝ 1 jointCriticalParameter criticalParameterOpenDomain := by
  intro p hp
  exact (article_joint_critical_C1 p.1 p.2.1 p.2.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2).contDiffWithinAt

end
end ViramelisIV
#print axioms ViramelisIV.article_joint_critical_C1
#print axioms ViramelisIV.article_joint_critical_C1_on_domain
