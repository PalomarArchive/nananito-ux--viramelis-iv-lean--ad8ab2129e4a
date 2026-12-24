module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JointCriticalSectionRoot
public import JointThresholdIFT

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

def criticalFullGraphPoint (p : CriticalParams) : ShootingFullParams :=
  fullParamJoin (p,jointCriticalParameter p)

theorem critical_full_graph_point_continuous (p0 : CriticalParams)
    (hq : 1/2<p0.1) (hq1 : p0.1<1) (hc : 0<p0.2.1) (hH : p0.2.1<height p0.1) (hη : 0<p0.2.2) :
    ContinuousAt criticalFullGraphPoint p0 := by
  have hh : Continuous fullParamJoin := by unfold fullParamJoin; fun_prop
  exact hh.continuousAt.comp (continuousAt_id.prodMk (joint_critical_parameter_continuous p0 hq hq1 hc hH hη))

theorem joint_critical_eventual_section_root (Y : ShootingFullParams→ℝ→ℝ) (W : ShootingFullParams→ℝ→(ℝ×ℝ))
    (p0 : CriticalParams) (ε S ρ R L U K A N : ℝ)
    (hq : 1/2<p0.1) (hq1 : p0.1<1) (hc : 0<p0.2.1) (hH : p0.2.1<height p0.1) (hη : 0<p0.2.2)
    (hε : 0<ε ∧ ε<1) (hS : 0<S) (hρ : 0<ρ) (hR : 0<R) (hL : 0<L) (hU : L≤U) (hK : 0≤K)
    (hA : 0<A) (hAa : A<leftThreshold p0.1)
    (hnN : fullGraphN (criticalFullGraphPoint p0)<N) (hNb : N<center p0.1)
    (hY : ∀ p∈closedBall (criticalFullGraphPoint p0) ρ,(∀ t≤0,Y p t∈Icc L U) ∧
        ∀ t<0,HasDerivAt (Y p) (jointSaddleField (p,ε*Real.exp t,Y p t)) t)
    (hinit : ∀ p∈closedBall (criticalFullGraphPoint p0) R,W p 0=jointFullShootingInitial p)
    (hphys : ∀ p∈closedBall (criticalFullGraphPoint p0) R,∀ t∈Icc 0 S,W p t∈Ioo (0:ℝ) 1 ×ˢ Ioo A N ∧
        HasDerivAt (W p) (jointFullShootingField (p,W p t)) t)
    (hLip : ∀ p∈closedBall (criticalFullGraphPoint p0) R,∀ v∈closedBall (criticalFullGraphPoint p0) R,∀ t∈Icc 0 S,dist (W p t) (W v t)≤K*dist p v)
    (hms : fullGraphL (criticalFullGraphPoint p0)<(W (criticalFullGraphPoint p0) S).2)
    (huε : 1-(W (criticalFullGraphPoint p0) S).1<ε)
    (huTiny : 1-(W (criticalFullGraphPoint p0) S).1<
        (fullGraphN (criticalFullGraphPoint p0)-fullGraphL (criticalFullGraphPoint p0))/(4*U)) :
    ∀ᶠ p in 𝓝 p0,jointFullSeparation Y (fun p=>W p S) ε (criticalFullGraphPoint p)=0 := by
  let P:=criticalFullGraphPoint
  let P0:=P p0
  let a:=leftThreshold p0.1
  let b:=center p0.1
  let l:=rootL p0.1 p0.2.1
  let k:=jointCriticalParameter p0
  let n:=shootingN a k
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  obtain ⟨hl1,hl2,_,_⟩:=roots_order p0.1 p0.2.1 hq hq1.le hc hH
  have ha0 : 0<a := by unfold a leftThreshold; linarith
  have hab : 2*b=1+a := by unfold a b leftThreshold center; ring
  have hk0 := (shooting_critical_parameter_spec p0.1 p0.2.1 p0.2.2 hq hq1 hc hH hη).1.1
  have geom:=shooting_parameter_geometry a b l k ⟨ha0,hl1⟩ hl2 hb.2 hab hk0
  have hln : l<n := geom.2.2.2.2.2.1
  have hnB : n<b := geom.2.2.2.2.2.2.1
  have hk1 : k<1 := geom.2.2.2.1
  have hP := critical_full_graph_point_continuous p0 hq hq1 hc hH hη
  have hl0 : fullGraphL P0=l := rfl
  have hn0 : fullGraphN P0=n := rfl
  have hgraph := joint_perturbed_graph_valid Y P0 ε ρ L U hq hq1 hc hH hη hk1
    ⟨lt_trans ha0 hl1,hln,hnB⟩ hε hρ hL hU hY
  let d:=min ε ((n-l)/(2*U))
  obtain ⟨hd,δ,hδ,hG⟩:=hgraph
  have hU0 : 0<U := lt_of_lt_of_le hL hU
  have huD : 1-(W P0 S).1<d := by
    apply lt_min huε
    calc 1-(W P0 S).1 < (n-l)/(4*U) := huTiny
      _ ≤ (n-l)/(2*U) := by
        apply div_le_div_of_nonneg_left (sub_nonneg.mpr hln.le) (by positivity)
        linarith
  have hW : ContinuousAt (fun p=>W p S) P0 := by
    let K0:NNReal:=⟨K,hK⟩
    have hlip : LipschitzOnWith K0 (fun p=>W p S) (closedBall P0 R) :=
      LipschitzOnWith.of_dist_le_mul fun p hp v hv=>hLip p hp v hv S ⟨hS.le,le_rfl⟩
    exact hlip.continuousOn.continuousAt (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hR)) ball_subset_closedBall)
  have hlC : ContinuousAt fullGraphL P0 := full_graphL_continuous P0
  have hnC : ContinuousAt fullGraphN P0 := full_graphN_continuousAt P0 hk1
  have haC : ContinuousAt (fun p:ShootingFullParams=>leftThreshold p.1) P0 := by unfold leftThreshold; fun_prop
  have hbC : ContinuousAt (fun p:ShootingFullParams=>center p.1) P0 := by unfold center; fun_prop
  have em : ∀ᶠ p in 𝓝 P0,fullGraphL p<(W p S).2 := hlC.eventually_lt hW.snd hms
  have eu : ∀ᶠ p in 𝓝 P0,1-(W p S).1<d := (hW.fst.const_sub 1).eventually_lt continuousAt_const huD
  have eA : ∀ᶠ p in 𝓝 P0,A<leftThreshold p.1 := continuousAt_const.eventually_lt haC hAa
  have eN : ∀ᶠ p in 𝓝 P0,fullGraphN p<N := hnC.eventually_lt continuousAt_const hnN
  have eB : ∀ᶠ p in 𝓝 P0,N<center p.1 := continuousAt_const.eventually_lt hbC hNb
  have eR : ∀ᶠ p in 𝓝 P0,p∈ball P0 R := isOpen_ball.mem_nhds (mem_ball_self hR)
  have eδ : ∀ᶠ p in 𝓝 P0,p∈ball P0 δ := isOpen_ball.mem_nhds (mem_ball_self hδ)
  have ep : ∀ᶠ p in 𝓝 p0,1/2<p.1 ∧ p.1<1 ∧ 0<p.2.1 ∧ p.2.1<height p.1 ∧ 0<p.2.2 := by
    have hqC : ContinuousAt (fun p:CriticalParams=>p.1) p0 := by fun_prop
    have hcC : ContinuousAt (fun p:CriticalParams=>p.2.1) p0 := by fun_prop
    have hHC : ContinuousAt (fun p:CriticalParams=>height p.1) p0 := by unfold height; fun_prop
    have hηC : ContinuousAt (fun p:CriticalParams=>p.2.2) p0 := by fun_prop
    exact (continuousAt_const.eventually_lt hqC hq).and ((hqC.eventually_lt continuousAt_const hq1).and
      ((continuousAt_const.eventually_lt hcC hc).and ((hcC.eventually_lt hHC hH).and (continuousAt_const.eventually_lt hηC hη))))
  filter_upwards [hP.tendsto.eventually em,hP.tendsto.eventually eu,hP.tendsto.eventually eA,hP.tendsto.eventually eN,hP.tendsto.eventually eB,
      hP.tendsto.eventually eR,hP.tendsto.eventually eδ,ep] with p hm hu hAa' hnN' hNb' hpR hpδ hp
  have hpR' : P p∈closedBall P0 R := ball_subset_closedBall hpR
  obtain ⟨hGlim,hG'⟩:=hG (P p) hpδ
  exact joint_critical_section_root Y W (P p) ε S A N d
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 rfl hS hA hAa' hnN' hNb'
    (hinit (P p) hpR') (hphys (P p) hpR') hm hu hGlim hG'

end
end ViramelisIV
#print axioms ViramelisIV.critical_full_graph_point_continuous
#print axioms ViramelisIV.joint_critical_eventual_section_root
