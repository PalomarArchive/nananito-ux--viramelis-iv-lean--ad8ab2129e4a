module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import SaddleTailVariation
public import ParamShootingFderiv

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem saddle_parameter_rhs_formula (F : ℝ×ℝ×ℝ→ℝ) (Y n : ℝ→ℝ) (u v nd b H c k η κ χ : ℝ)
    (hu : 0<u ∧ u<1) (hb : 0<b ∧ b<1) (hη : 0<η)
    (hm : 0<n 0-u*Y 0 ∧ n 0-u*Y 0<b)
    (hg : shootingG b H c η (n 0-u*Y 0)≠0)
    (hCD : ContDiffAt ℝ 1 F (0,u,Y 0))
    (hY : HasDerivAt Y v 0) (hn : HasDerivAt n nd 0)
    (hEq : ∀ᶠ p in 𝓝 (0:ℝ),F (p,u,Y p) =
      (shootingF b (k+κ*p) (n p-u*Y p)-(1-u)) /
      (X (1-u)*shootingG b H (c+χ*p) η (n p-u*Y p))-Y p) :
    let m:=n 0-u*Y 0
    let V:=nd-u*v
    let g:=shootingG b H c η m
    let w:=shootingF b k m-(1-u)
    let Fm:=shootingSlope b k m
    let gm:=shootingGD b H c η m
    let P:=-χ/(η*M m*(b-m))
    let Q:=-κ*shootingH b m
    partialY F 0 u (Y 0)*v+partialP F 0 u (Y 0)=
      (Fm*V+Q)/(u*(1-u)*g)-w*(gm*V+P)/(u*(1-u)*g^2)-v := by
  dsimp only
  let m:=fun p=>n p-u*Y p
  let V:=nd-u*v
  let x:=1-u
  let g:=shootingG b H c η (m 0)
  let w:=shootingF b k (m 0)-x
  let Fm:=shootingSlope b k (m 0)
  let gm:=shootingGD b H c η (m 0)
  let P:=-χ/(η*M (m 0)*(b-m 0))
  let Q:=-κ*shootingH b (m 0)
  have hmd : HasDerivAt m V 0 := hn.sub (hY.const_mul u)
  have hX : X x≠0 := by unfold X x; exact (mul_pos (sub_pos.mpr hu.2) (by linarith)).ne'
  let G:=paramShooting b H c k η κ χ
  have hD : HasFDerivAt G (fderiv ℝ G (0,(x,m 0))) (0,(x,m 0)) :=
    (param_shooting_contDiffAt b H c k η κ χ (0,(x,m 0)) hb hη hm).differentiableAt (by norm_num) |>.hasFDerivAt
  have hline : HasDerivAt (fun p:ℝ=>(p,(x,m p))) (1,(0,V)) 0 := (hasDerivAt_id (0:ℝ)).prodMk ((hasDerivAt_const (0:ℝ) x).prodMk hmd)
  have ht : HasDerivAt (fun p:ℝ=>G (p,(x,m p)))
      ((fderiv ℝ G (0,(x,m 0))) (1,(0,V))) 0 :=
    by
      have hd' : HasFDerivAt G (fderiv ℝ G (0,(x,m 0))) ((fun p:ℝ=>(p,(x,m p))) 0) := hD
      exact hd'.comp_hasDerivAt (0:ℝ) hline
  have hForm := param_shooting_fderiv_formula b H c k η κ χ x (m 0) 0 V hb hm hη
  change (fderiv ℝ G (0,(x,m 0))) (1,(0,V)) = _ at hForm
  rw [hForm] at ht
  have hV1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) ht
  have hV2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) ht
  have hW : HasDerivAt (fun p=>shootingF b (k+κ*p) (m p)-x) (Fm*V+Q) 0 := by
    convert hV2 using 1
    · rfl
    · change Fm*V+Q=shootingSlope b k (m 0)*V-0-κ*shootingH b (m 0)
      unfold Fm Q
      ring
  have hG : HasDerivAt (fun p=>X x*shootingG b H (c+χ*p) η (m p)) (X x*(gm*V+P)) 0 := by
    convert hV1 using 1
    · rfl
    · change X x*(gm*V+P)=(1-2*x)*0*shootingG b H c η (m 0)+X x*(shootingGD b H c η (m 0)*V-χ/(η*M (m 0)*(b-m 0)))
      unfold gm P
      ring
  have hF := hW.div hG (by simp only [mul_zero,add_zero]; exact mul_ne_zero hX hg)
  have hphys := hF.sub hY
  have hactual : HasDerivAt (fun p=>F (p,u,Y p))
      (partialY F 0 u (Y 0)*v+partialP F 0 u (Y 0)) 0 := by
    have hh := (hCD.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).prodMk ((hasDerivAt_const (0:ℝ) u).prodMk hY))
    convert hh using 1
    · rfl
    · unfold partialY partialP
      rw [mul_comm _ v,←smul_eq_mul,←map_smul,←map_add]
      congr 1
      ext <;> simp
  have hphys' := hphys.congr_of_eventuallyEq hEq
  have h' := hactual.unique hphys'
  rw [h'] 
  simp only [m,x,mul_zero,add_zero]
  unfold Fm gm P Q V
  change _ = _
  unfold X
  field_simp [hu.1.ne',sub_ne_zero.mpr hu.2.ne',hg]
  ring

end
end ViramelisIV
#print axioms ViramelisIV.saddle_parameter_rhs_formula
