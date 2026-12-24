module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.Gronwall
public import CriticalTangentPeriodicity
public import CriticalCostContinuousPrep

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

abbrev CriticalParams := ℝ×(ℝ×ℝ)

def jointShootingRaw (j : ℝ) (z : CriticalParams×(ℝ×ℝ)) : ℝ×ℝ :=
  shootingVector (center z.1.1) (height z.1.1) z.1.2.1 j z.1.2.2 z.2

theorem joint_shooting_raw_continuous (j : ℝ) (z : CriticalParams×(ℝ×ℝ))
    (hb : 0<center z.1.1 ∧ center z.1.1<1) (hη : 0<z.1.2.2)
    (hm : 0<z.2.2 ∧ z.2.2<center z.1.1) :
    ContinuousAt (jointShootingRaw j) z := by
  let b:=fun p : CriticalParams×(ℝ×ℝ)=>center p.1.1
  let H:=fun p : CriticalParams×(ℝ×ℝ)=>height p.1.1
  let m:=fun p : CriticalParams×(ℝ×ℝ)=>p.2.2
  have hbC : ContinuousAt b z := by unfold b center; fun_prop
  have hHC : ContinuousAt H z := by unfold H height; fun_prop
  have hmC : ContinuousAt m z := by unfold m; fun_prop
  have hbc : b z≠0 := hb.1.ne'
  have hmb : b z-m z≠0 := sub_ne_zero.mpr hm.2.ne'
  have hH := hmC.div (hbC.sub hmC) hmb
  have h0 : ContinuousAt (fun p=>1/(2*b p)) z :=
    continuousAt_const.div (hbC.const_mul 2) (by change (2:ℝ)*b z≠0; exact mul_ne_zero (by norm_num) hbc)
  have hF : ContinuousAt (fun p=>1/(2*b p)+(1/(2*b p)-j)*(m p/(b p-m p))) z := h0.add ((h0.sub continuousAt_const).mul hH)
  have hGnum : ContinuousAt (fun p=>H p-(m p-b p)^2/2-p.1.2.1) z := by fun_prop
  have hGden : ContinuousAt (fun p=>p.1.2.2*M (m p)*(b p-m p)) z := by unfold M; fun_prop
  have hden : z.1.2.2*M (m z)*(b z-m z)≠0 := by
    unfold M m b
    exact (mul_pos (mul_pos hη (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb.2)))) (sub_pos.mpr hm.2)).ne'
  have hG := hGnum.div hGden hden
  have hX : ContinuousAt (fun p : CriticalParams×(ℝ×ℝ)=>X p.2.1) z := by unfold X; fun_prop
  have hx : ContinuousAt (fun p : CriticalParams×(ℝ×ℝ)=>p.2.1) z := by fun_prop
  exact (hX.mul hG).prodMk (hF.sub hx)

theorem compact_field_parameter_uniform (F : CriticalParams×(ℝ×ℝ)→ℝ×ℝ)
    (p0 : CriticalParams) (R A N : ℝ)
    (hR : 0<R) (hAN : A≤N)
    (hF : ContinuousOn F (closedBall p0 R ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc A N))) :
    ∀ e>0,∃ δ>0,∀ p,dist p p0<δ → dist p p0≤R ∧
      ∀ w,dist (F (p,clampRect A N w)) (F (p0,clampRect A N w))<e := by
  have hcomp : IsCompact (closedBall p0 R ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc A N)) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have hUC := Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous hF)
  intro e he
  obtain ⟨δ,hδ,hUC'⟩ := hUC e he
  refine ⟨min δ R,lt_min hδ hR,?_⟩
  intro p hp
  have hpR : dist p p0≤R := (lt_of_lt_of_le hp (min_le_right _ _)).le
  refine ⟨hpR,?_⟩
  intro w
  have hw := clampRect_mem A N hAN w
  apply hUC' (p,clampRect A N w) ⟨hpR,hw⟩ (p0,clampRect A N w)
    ⟨by simpa only [Metric.mem_closedBall,dist_self] using hR.le,hw⟩
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  exact lt_of_lt_of_le hp (min_le_left _ _)

theorem compact_field_path_uniform
    (F : CriticalParams×(ℝ×ℝ)→ℝ×ℝ) (Z : CriticalParams→ℝ→ℝ×ℝ)
    (p0 : CriticalParams) (R A N T : ℝ) (K : NNReal)
    (hR : 0<R) (hAN : A≤N) (hT : 0≤T)
    (hF : ContinuousOn F (closedBall p0 R ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc A N)))
    (hLip : LipschitzWith K (fun w=>F (p0,clampRect A N w)))
    (h0 : ContinuousAt (fun p=>Z p 0) p0)
    (hZ0 : ∀ t,HasDerivAt (Z p0) (F (p0,clampRect A N (Z p0 t))) t)
    (hZ : ∀ p,dist p p0≤R → ∀ t,HasDerivAt (Z p) (F (p,clampRect A N (Z p t))) t) :
    ∀ e>0,∃ δ>0,∀ p,dist p p0<δ → ∀ t∈Icc 0 T,dist (Z p t) (Z p0 t)<e := by
  let L:=gronwallBound 1 K 1 T
  have hL : 0≤L := by
    have hh := gronwallBound_mono (δ:=1) (ε:=1) zero_le_one zero_le_one K.coe_nonneg hT
    rw [gronwallBound_x0] at hh
    exact le_trans zero_le_one hh
  intro e he
  let ε:=e/(L+1)
  have hε : 0<ε := div_pos he (by linarith)
  obtain ⟨δ0,hδ0,hU⟩ := compact_field_parameter_uniform F p0 R A N hR hAN hF ε hε
  obtain ⟨δ1,hδ1,hB⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp h0.tendsto ε hε)
  refine ⟨min δ0 δ1,lt_min hδ0 hδ1,?_⟩
  intro p hp t ht
  obtain ⟨hpR,hFdiff⟩ := hU p (lt_of_lt_of_le hp (min_le_left _ _))
  have hI : dist (Z p 0) (Z p0 0)≤ε := (hB (lt_of_lt_of_le hp (min_le_right _ _))).le
  have hh := dist_le_of_approx_trajectories_ODE
      (v:=fun _ w=>F (p0,clampRect A N w))
      (f:=Z p) (g:=Z p0) (f':=fun t=>F (p,clampRect A N (Z p t)))
      (g':=fun t=>F (p0,clampRect A N (Z p0 t)))
      (a:=0) (b:=T) (K:=K) (εf:=ε) (εg:=0) (δ:=ε)
      (fun _=>hLip)
      (fun u hu=>(hZ p hpR u).continuousAt.continuousWithinAt)
      (fun u hu=>(hZ p hpR u).hasDerivWithinAt)
      (fun u hu=>(hFdiff (Z p u)).le)
      (fun u hu=>(hZ0 u).continuousAt.continuousWithinAt)
      (fun u hu=>(hZ0 u).hasDerivWithinAt)
      (fun u hu=>by simp) hI t ht
  simp only [add_zero,sub_zero] at hh
  have hmono := gronwallBound_mono hε.le hε.le K.coe_nonneg ht.2
  have hEq : gronwallBound ε (K:ℝ) ε T=L*ε := by
    unfold L gronwallBound
    split_ifs with h
    · ring
    · field_simp [h]
  have hle : dist (Z p t) (Z p0 t)≤L*ε := le_trans hh (hEq ▸ hmono)
  have hsmall : L*ε<e := by
    unfold ε
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  exact lt_of_le_of_lt hle hsmall

end
end ViramelisIV
#print axioms ViramelisIV.joint_shooting_raw_continuous
#print axioms ViramelisIV.compact_field_parameter_uniform
#print axioms ViramelisIV.compact_field_path_uniform