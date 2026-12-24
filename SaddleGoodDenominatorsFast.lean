module
public import PhysicalSaddleCMSmooth
public import JointPerturbedGraph

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 1500000

def scalarSaddleDenGood (z : ShootingFullParams×ℝ×ℝ) : Prop :=
  let b:=center z.1.1
  let n:=shootingN (leftThreshold z.1.1) z.1.2.2.2
  let m:=n-z.2.1*z.2.2
  z.1.2.2.2≠1 ∧ b≠0 ∧
  (b-n)*(b-m)≠0 ∧ z.1.2.2.1*M m*(b-m)≠0 ∧
  saddleDenominator b n (height z.1.1) z.1.2.1 z.1.2.2.1 z.2.1 z.2.2≠0

theorem scalar_saddle_den_good_near_base (p0 : ShootingFullParams) (y0 : ℝ)
    (hq : 1/2<p0.1) (hq1 : p0.1<1) (hη : 0<p0.2.2.1) (hk : p0.2.2.2<1)
    (hn : 0<fullGraphN p0 ∧ fullGraphN p0<center p0.1)
    (hg : 0<shootingG (center p0.1) (height p0.1) p0.2.1 p0.2.2.1 (fullGraphN p0)) :
    ∀ᶠ z in 𝓝 (p0,(0:ℝ),y0),scalarSaddleDenGood z := by
  let z0 : ShootingFullParams×ℝ×ℝ := (p0,0,y0)
  let B:=fun z:ShootingFullParams×ℝ×ℝ=>center z.1.1
  let N:=fun z:ShootingFullParams×ℝ×ℝ=>fullGraphN z.1
  let m:=fun z:ShootingFullParams×ℝ×ℝ=>N z-z.2.1*z.2.2
  let E:=fun z:ShootingFullParams×ℝ×ℝ=>z.1.2.2.1
  let H:=fun z:ShootingFullParams×ℝ×ℝ=>height z.1.1
  let C:=fun z:ShootingFullParams×ℝ×ℝ=>z.1.2.1
  let K:=fun z:ShootingFullParams×ℝ×ℝ=>z.1.2.2.2
  have hb : 0<center p0.1 ∧ center p0.1<1 := by unfold center; constructor <;> linarith
  have hB : ContinuousAt B z0 := by unfold B center; fun_prop
  have hN : ContinuousAt N z0 := (full_graphN_continuousAt p0 hk).comp' (f:=fun z:ShootingFullParams×ℝ×ℝ=>z.1) continuousAt_fst
  have hm : ContinuousAt m z0 := by unfold m; exact hN.sub (by fun_prop)
  have hE : ContinuousAt E z0 := by unfold E; fun_prop
  have hH : ContinuousAt H z0 := by unfold H height; fun_prop
  have hC : ContinuousAt C z0 := by unfold C; fun_prop
  have hK : ContinuousAt K z0 := by unfold K; fun_prop
  have hsec : ContinuousAt (fun z=>(B z-N z)*(B z-m z)) z0 := (hB.sub hN).mul (hB.sub hm)
  have hGD : ContinuousAt (fun z=>E z*M (m z)*(B z-m z)) z0 := by
    unfold M
    exact (hE.mul (hm.mul (continuousAt_const.sub hm))).mul (hB.sub hm)
  have hGN : ContinuousAt (fun z=>activeF (B z) (H z) (C z) (m z)) z0 := by
    unfold activeF
    exact (hH.sub (((hm.sub hB).pow 2).div_const 2)).sub hC
  have hsec0 : (B z0-N z0)*(B z0-m z0)≠0 := by
    unfold B N m z0
    simp only [zero_mul,sub_zero]
    exact mul_ne_zero (sub_ne_zero.mpr hn.2.ne') (sub_ne_zero.mpr hn.2.ne')
  have hGD0 : E z0*M (m z0)*(B z0-m z0)≠0 := by
    unfold E M m N B z0
    simp only [zero_mul,sub_zero]
    exact (mul_pos (mul_pos hη (mul_pos hn.1 (sub_pos.mpr (lt_trans hn.2 hb.2)))) (sub_pos.mpr hn.2)).ne'
  have hG := hGN.div hGD hGD0
  have hDEN : ContinuousAt (fun z=>saddleDenominator (B z) (N z) (H z) (C z) (E z) z.2.1 z.2.2) z0 := by
    change ContinuousAt (fun z=>(1-z.2.1)*(activeF (B z) (H z) (C z) (m z)/(E z*M (m z)*(B z-m z)))) z0
    exact (continuousAt_const.sub (by fun_prop)).mul hG
  have hDEN0 : saddleDenominator (B z0) (N z0) (H z0) (C z0) (E z0) z0.2.1 z0.2.2≠0 := by
    unfold B N H C E z0 saddleDenominator
    simpa only [zero_mul,sub_zero,one_mul] using hg.ne'
  filter_upwards [hK.eventually_ne hk.ne,hB.eventually_ne hb.1.ne',hsec.eventually_ne hsec0,hGD.eventually_ne hGD0,hDEN.eventually_ne hDEN0] with z h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4,h5⟩

theorem physical_saddle_cm_good_denoms (p : ShootingFullParams) (u Y : C(SmoothUnitInterval,ℝ))
    (hgood : ∀ t:SmoothUnitInterval,scalarSaddleDenGood (p,u t,Y t)) :
    (∀ t,saddleCMSecDen u (physicalSaddleCoeffs p,Y) t≠0) ∧
    (∀ t,saddleCMGDen u (physicalSaddleCoeffs p,Y) t≠0) ∧
    (∀ t,saddleCMFullDen u (physicalSaddleCoeffs p,Y) t≠0) := by
  have hs (t:SmoothUnitInterval) : saddleCMSecDen u (physicalSaddleCoeffs p,Y) t≠0 := by
    simpa [saddleCMSecDen,saddleCMB,saddleCMN,saddleCMM,physicalSaddleCoeffs] using (hgood t).2.2.1
  have hgEq (t:SmoothUnitInterval) : saddleCMGDen u (physicalSaddleCoeffs p,Y) t=
      p.2.2.1*M (fullGraphN p-u t*Y t)*(center p.1-(fullGraphN p-u t*Y t)) := by
    unfold saddleCMGDen saddleCME saddleCMM saddleCMN saddleCMB physicalSaddleCoeffs M fullGraphN
    simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,ContinuousMap.const_apply]
    ring
  have hg (t:SmoothUnitInterval) : saddleCMGDen u (physicalSaddleCoeffs p,Y) t≠0 := by
    rw [hgEq]
    exact (hgood t).2.2.2.1
  refine ⟨hs,hg,?_⟩
  intro t
  have hNumEq : saddleCMGNum u (physicalSaddleCoeffs p,Y) t=
      activeF (center p.1) (height p.1) p.2.1 (fullGraphN p-u t*Y t) := by
    unfold saddleCMGNum saddleCMM saddleCMN saddleCMB saddleCMC saddleCMH physicalSaddleCoeffs activeF fullGraphN
    simp only [ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.const_apply,
      ContinuousMap.pow_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  unfold saddleCMFullDen saddleCMG
  simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply]
  rw [continuous_map_inverse_apply _ hg,hNumEq,hgEq]
  change saddleDenominator (center p.1) (fullGraphN p) (height p.1) p.2.1 p.2.2.1 (u t) (Y t) ≠0
  exact (hgood t).2.2.2.2

end
end ViramelisIV
#print axioms ViramelisIV.scalar_saddle_den_good_near_base
#print axioms ViramelisIV.physical_saddle_cm_good_denoms
