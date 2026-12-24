module
public import JointParameterUniform

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

def jointParameterGood (A N hi j : ℝ) (p : CriticalParams) : Prop :=
  let q:=p.1
  let c:=p.2.1
  let η:=p.2.2
  let a:=leftThreshold q
  let b:=center q
  let l:=rootL q c
  1/2<q ∧ q<1 ∧ 0<c ∧ c<height q ∧ 0<η ∧ A<a ∧
  shootingDl a l<j ∧ j<hi ∧ hi<shootingK0 b ∧ shootingN a hi<N ∧ N<b

theorem joint_parameter_good_local (A N hi j : ℝ) (p0 : CriticalParams)
    (h0 : jointParameterGood A N hi j p0) :
    ∃ R>0,∀ p,dist p p0≤R → jointParameterGood A N hi j p := by
  let q:=fun p : CriticalParams=>p.1
  let c:=fun p : CriticalParams=>p.2.1
  let η:=fun p : CriticalParams=>p.2.2
  let a:=fun p=>leftThreshold (q p)
  let b:=fun p=>center (q p)
  let l:=fun p=>rootL (q p) (c p)
  let H:=fun p=>height (q p)
  obtain ⟨hq,hq1,hc,hH,hη,hA,hlo,hjhi,hhi,hN,hNb⟩:=h0
  have hqC : ContinuousAt q p0 := by unfold q; fun_prop
  have hcC : ContinuousAt c p0 := by unfold c; fun_prop
  have hηC : ContinuousAt η p0 := by unfold η; fun_prop
  have haC : ContinuousAt a p0 := by unfold a q leftThreshold; fun_prop
  have hbC : ContinuousAt b p0 := by unfold b q center; fun_prop
  have hlC : ContinuousAt l p0 := by unfold l rootL q c center height; fun_prop
  have hHC : ContinuousAt H p0 := by unfold H height q; fun_prop
  obtain ⟨hl1,hl2,_,_⟩ := roots_order (q p0) (c p0) hq hq1.le hc hH
  have ha0 : 0<a p0 := by unfold a leftThreshold q; linarith
  have hb0 : 0<b p0 ∧ b p0<1 := by unfold b center q; constructor <;> linarith
  have hab : 2*b p0=1+a p0 := by unfold a b q center leftThreshold; ring
  have hgeom := shooting_parameter_geometry (a p0) (b p0) (l p0) hi ⟨ha0,hl1⟩ hl2 hb0.2 hab ⟨lt_trans hlo hjhi,hhi⟩
  have hdC : ContinuousAt (fun p=>shootingDl (a p) (l p)) p0 := by
    unfold shootingDl
    exact continuousAt_const.sub (haC.div (hlC.const_mul 2) (by change (2:ℝ)*l p0≠0; exact mul_ne_zero (by norm_num) (lt_trans ha0 hl1).ne'))
  have hkC : ContinuousAt (fun p=>shootingK0 (b p)) p0 := by
    unfold shootingK0
    exact continuousAt_const.div (hbC.const_mul 2) (by change (2:ℝ)*b p0≠0; exact mul_ne_zero (by norm_num) hb0.1.ne')
  have hnC : ContinuousAt (fun p=>shootingN (a p) hi) p0 := by
    unfold shootingN
    exact haC.div continuousAt_const (by linarith [hgeom.2.2.2.1])
  have e1 : ∀ᶠ p in 𝓝 p0,1/2<q p := continuousAt_const.eventually_lt hqC hq
  have e2 : ∀ᶠ p in 𝓝 p0,q p<1 := hqC.eventually_lt continuousAt_const hq1
  have e3 : ∀ᶠ p in 𝓝 p0,0<c p := continuousAt_const.eventually_lt hcC hc
  have e4 : ∀ᶠ p in 𝓝 p0,c p<H p := hcC.eventually_lt hHC hH
  have e5 : ∀ᶠ p in 𝓝 p0,0<η p := continuousAt_const.eventually_lt hηC hη
  have e6 : ∀ᶠ p in 𝓝 p0,A<a p := continuousAt_const.eventually_lt haC hA
  have e7 : ∀ᶠ p in 𝓝 p0,shootingDl (a p) (l p)<j := hdC.eventually_lt continuousAt_const hlo
  have e8 : ∀ᶠ p in 𝓝 p0,hi<shootingK0 (b p) := continuousAt_const.eventually_lt hkC hhi
  have e9 : ∀ᶠ p in 𝓝 p0,shootingN (a p) hi<N := hnC.eventually_lt continuousAt_const hN
  have e10 : ∀ᶠ p in 𝓝 p0,N<b p := continuousAt_const.eventually_lt hbC hNb
  have hE : ∀ᶠ p in 𝓝 p0,jointParameterGood A N hi j p := by
    filter_upwards [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10] with p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨h1,h2,h3,h4,h5,h6,h7,hjhi,h8,h9,h10⟩
  obtain ⟨ε,hε,hB⟩ := Metric.eventually_nhds_iff.mp hE
  exact ⟨ε/2,by positivity,fun p hp=>hB (by linarith)⟩

theorem joint_parameter_good_geometry (A N hi j : ℝ) (p : CriticalParams)
    (_hA0 : 0<A) (h : jointParameterGood A N hi j p) :
    let a:=leftThreshold p.1
    let b:=center p.1
    let l:=rootL p.1 p.2.1
    0<b ∧ b<1 ∧ 0<a ∧ a<l ∧ l<shootingN a j ∧ shootingN a j<shootingN a hi ∧
      shootingN a hi<N ∧ N<b ∧ A≤N ∧ j<1 ∧ hi<1 ∧
      0<shootingF b j a ∧ shootingF b j a<1 := by
  obtain ⟨hq,hq1,hc,hH,hη,hA,hlo,hjhi,hhi,hN,hNb⟩ := h
  let a:=leftThreshold p.1
  let b:=center p.1
  let l:=rootL p.1 p.2.1
  obtain ⟨hl1,hl2,_,_⟩ := roots_order p.1 p.2.1 hq hq1.le hc hH
  have ha0 : 0<a := by unfold a leftThreshold; linarith
  have hb0 : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have hab : 2*b=1+a := by unfold b a center leftThreshold; ring
  have gj := shooting_parameter_geometry a b l j ⟨ha0,hl1⟩ hl2 hb0.2 hab ⟨hlo,lt_trans hjhi hhi⟩
  have ghi := shooting_parameter_geometry a b l hi ⟨ha0,hl1⟩ hl2 hb0.2 hab ⟨lt_trans hlo hjhi,hhi⟩
  have hn : shootingN a j<shootingN a hi := shootingN_strictMono a ha0 gj.2.2.2.1 ghi.2.2.2.1 hjhi
  exact ⟨hb0.1,hb0.2,ha0,hl1,gj.2.2.2.2.2.1,hn,hN,hNb,by linarith [hA,hl1,gj.2.2.2.2.2.1,hn,hN],gj.2.2.2.1,ghi.2.2.2.1,
    lt_trans (by linarith [gj.1]) gj.2.2.2.2.2.2.2.2.1,gj.2.2.2.2.2.2.2.2.2⟩

end
end ViramelisIV
#print axioms ViramelisIV.joint_parameter_good_local
#print axioms ViramelisIV.joint_parameter_good_geometry