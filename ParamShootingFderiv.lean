module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import ParamShooting
public import SaddleRegularField
public import ShootingVariationalPartials

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem param_shooting_fderiv_formula (b H c k η κ χ x m u v : ℝ)
    (hb : 0<b ∧ b<1) (hm : 0<m ∧ m<b) (hη : 0<η) :
    (fderiv ℝ (paramShooting b H c k η κ χ) (0,(x,m))) (1,(u,v)) =
      ((1-2*x)*u*shootingG b H c η m+X x*(shootingGD b H c η m*v-χ/(η*M m*(b-m))),
        shootingSlope b k m*v-u-κ*shootingH b m) := by
  let xx:=fun p:ℝ=>x+p*u
  let mm:=fun p:ℝ=>m+p*v
  have hx : HasDerivAt xx u 0 := by
    simpa only [one_mul,id_eq] using ((hasDerivAt_id (0:ℝ)).mul_const u).const_add x
  have hy : HasDerivAt mm v 0 := by
    simpa only [one_mul,id_eq] using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add m
  have hx0 : xx 0=x := by simp [xx]
  have hy0 : mm 0=m := by simp [mm]
  have hline : HasDerivAt (fun p:ℝ => (p,(xx p,mm p))) (1,(u,v)) 0 := (hasDerivAt_id (0:ℝ)).prodMk (hx.prodMk hy)
  have hCD := param_shooting_contDiffAt b H c k η κ χ (0,(x,m)) hb hη hm
  have hh : HasDerivAt (fun p=>paramShooting b H c k η κ χ (p,(xx p,mm p)))
      ((fderiv ℝ (paramShooting b H c k η κ χ) (0,(x,m))) (1,(u,v))) 0 := by
    have hh' : HasFDerivAt (paramShooting b H c k η κ χ) (fderiv ℝ (paramShooting b H c k η κ χ) (0,(x,m))) (0,(xx 0,mm 0)) := by
      rw [hx0,hy0]
      exact (hCD.differentiableAt (by norm_num)).hasFDerivAt
    exact hh'.comp_hasDerivAt (0:ℝ) hline
  have hmden : η*M m*(b-m)≠0 := by unfold M; exact (mul_pos (mul_pos hη (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb.2)))) (sub_pos.mpr hm.2)).ne'
  have hg1 : HasDerivAt (fun p=>shootingG b H c η (mm p)) (shootingGD b H c η m*v) 0 :=
    (by
      have hd : HasDerivAt (shootingG b H c η) (shootingGD b H c η m) (mm 0) := by rw [hy0]; exact shootingG_derivative_height b H c η m hb hm hη
      exact hd.comp (0:ℝ) hy)
  have hden : DifferentiableAt ℝ (fun p=>η*M (mm p)*(b-mm p)) 0 := by
    unfold M mm
    fun_prop
  have hdenInv : DifferentiableAt ℝ (fun p=>(η*M (mm p)*(b-mm p))⁻¹) 0 :=
    hden.inv (by simpa only [hy0] using hmden)
  have hG2 : HasDerivAt (fun p=>p*(-χ)*(η*M (mm p)*(b-mm p))⁻¹)
      (-χ/(η*M m*(b-m))) 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).mul_const (-χ)).mul hdenInv.hasDerivAt
    convert h using 1
    · rfl
    · simp [hy0,div_eq_mul_inv]
  have hgEq : (fun p=>shootingG b H (c+χ*p) η (mm p)) =
      (fun p=>shootingG b H c η (mm p)+p*(-χ)*(η*M (mm p)*(b-mm p))⁻¹) := by
    funext p
    unfold shootingG activeF
    rw [div_eq_mul_inv,div_eq_mul_inv]
    ring
  have hg : HasDerivAt (fun p=>shootingG b H (c+χ*p) η (mm p))
      (shootingGD b H c η m*v-χ/(η*M m*(b-m))) 0 := by
    rw [hgEq]
    convert hg1.add hG2 using 1
    ring
  have hF1 : HasDerivAt (fun p=>shootingF b k (mm p)) (shootingSlope b k m*v) 0 :=
    (by
      have hd : HasDerivAt (shootingF b k) (shootingSlope b k m) (mm 0) := by rw [hy0]; exact shootingF_derivative b k m hm.2.ne
      exact hd.comp (0:ℝ) hy)
  have hH : HasDerivAt (fun p=>shootingH b (mm p)) (b/(b-m)^2*v) 0 :=
    (by
      have hd : HasDerivAt (shootingH b) (b/(b-m)^2) (mm 0) := by rw [hy0]; exact shootingH_derivative b m hm.2.ne
      exact hd.comp (0:ℝ) hy)
  have hF2 : HasDerivAt (fun p=>p*(-κ)*shootingH b (mm p)) (-κ*shootingH b m) 0 := by
    convert ((hasDerivAt_id (0:ℝ)).mul_const (-κ)).mul hH using 1
    · rfl
    · simp [hy0]
  have hFeq : (fun p=>shootingF b (k+κ*p) (mm p)) =
      (fun p=>shootingF b k (mm p)+p*(-κ)*shootingH b (mm p)) := by
    funext p
    unfold shootingF
    ring
  have hf : HasDerivAt (fun p=>shootingF b (k+κ*p) (mm p)) (shootingSlope b k m*v-κ*shootingH b m) 0 := by
    rw [hFeq]
    convert hF1.add hF2 using 1
    ring
  have hX : HasDerivAt X (1-2*x) x := by
    convert (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1) using 1
    · rfl
    · simp [id_eq]; ring
  have hXd : HasDerivAt (fun p=>X (xx p)) ((1-2*x)*u) 0 := (by
    have hd : HasDerivAt X (1-2*x) (xx 0) := by rw [hx0]; exact hX
    exact hd.comp (0:ℝ) hx)
  have hpair : HasDerivAt (fun p=>paramShooting b H c k η κ χ (p,(xx p,mm p)))
      ((1-2*x)*u*shootingG b H c η m+X x*(shootingGD b H c η m*v-χ/(η*M m*(b-m))),
        shootingSlope b k m*v-u-κ*shootingH b m) 0 := by
    convert (hXd.mul hg).prodMk (hf.sub hx) using 1
    · rfl
    · simp only [hx0,hy0,mul_zero,add_zero]
      congr 1
      ring
  exact hh.unique hpair

end
end ViramelisIV
#print axioms ViramelisIV.param_shooting_fderiv_formula
