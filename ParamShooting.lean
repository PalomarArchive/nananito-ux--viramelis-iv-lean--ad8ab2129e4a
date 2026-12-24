module
public import FiniteFamilyVariation
public import ShootingParameterDependence

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

def paramShooting (b H c k η κ χ : ℝ) (z : ℝ×(ℝ×ℝ)) : ℝ×ℝ :=
  shootingVector b H (c+χ*z.1) (k+κ*z.1) η z.2

theorem param_shooting_contDiffAt (b H c k η κ χ : ℝ) (z : ℝ×(ℝ×ℝ))
    (hb : 0<b ∧ b<1) (hη : 0<η) (hm : 0<z.2.2 ∧ z.2.2<b) :
    ContDiffAt ℝ 1 (paramShooting b H c k η κ χ) z := by
  let Z : ℝ×(ℝ×ℝ)→ℝ := fun q=>q.2.2
  have hZ : ContDiffAt ℝ 1 Z z := by unfold Z; fun_prop
  have hden : ContDiffAt ℝ 1 (fun q=>b-Z q) z := by fun_prop
  have hH := hZ.div hden (sub_ne_zero.mpr hm.2.ne')
  have hk : ContDiffAt ℝ 1 (fun q : ℝ×(ℝ×ℝ)=>1/(2*b)-(k+κ*q.1)) z := by fun_prop
  have hF := (contDiffAt_const (c:=1/(2*b))).add (hk.mul hH)
  have hGnum : ContDiffAt ℝ 1 (fun q : ℝ×(ℝ×ℝ)=>H-(Z q-b)^2/2-(c+χ*q.1)) z := by fun_prop
  have hGden : ContDiffAt ℝ 1 (fun q : ℝ×(ℝ×ℝ)=>η*M (Z q)*(b-Z q)) z := by unfold M; fun_prop
  have hG := hGnum.div hGden (by unfold M Z; exact (mul_pos (mul_pos hη (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb.2)))) (sub_pos.mpr hm.2)).ne')
  have hX : ContDiffAt ℝ 1 (fun q : ℝ×(ℝ×ℝ)=>X q.2.1) z := by unfold X; fun_prop
  have hx : ContDiffAt ℝ 1 (fun q : ℝ×(ℝ×ℝ)=>q.2.1) z := by fun_prop
  exact (hX.mul hG).prodMk (hF.sub hx)

theorem param_shooting_difference (b H c k η κ χ A N : ℝ) (p q : ℝ) (z : ℝ×ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hA : 0<A) (hAN : A≤N) (hNb : N<b) :
    dist (paramShooting b H c k η κ χ (p,clampRect A N z))
      (paramShooting b H c k η κ χ (q,clampRect A N z)) ≤
      (|κ| *(N/(b-N))+|χ| /(η*A*(1-N)*(b-N)))*|p-q| := by
  let x:=clampReal 0 1 z.1
  let m:=clampReal A N z.2
  have hx := clampReal_mem 0 1 z.1 (by norm_num)
  have hm := clampReal_mem A N z.2 hAN
  have hx' : x∈Icc 0 1 := hx
  have hm' : m∈Icc A N := hm
  have hm0 : 0<m := lt_of_lt_of_le hA hm'.1
  have hmb : m<b := lt_of_le_of_lt hm'.2 hNb
  have hN0 : 0<N := lt_of_lt_of_le hA hAN
  have hN1 : N<1 := lt_trans hNb hb.2
  have hd0 : 0<η*A*(1-N)*(b-N) := by positivity
  have hd1 : 0<η*M m*(b-m) := by unfold M; exact mul_pos (mul_pos hη (mul_pos hm0 (sub_pos.mpr (lt_trans hmb hb.2)))) (sub_pos.mpr hmb)
  have hden : η*A*(1-N)*(b-N) ≤ η*M m*(b-m) := by
    have h1 : A*(1-N)≤m*(1-m) := by
      exact mul_le_mul hm'.1 (by linarith [hm'.2]) (sub_nonneg.mpr hN1.le) hm0.le
    unfold M
    calc _ = η*(A*(1-N))*(b-N) := by ring
      _ ≤ η*(m*(1-m))*(b-m) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hη.le) (by linarith [hm'.2])
          (sub_nonneg.mpr hNb.le) (mul_nonneg hη.le (mul_nonneg hm0.le (sub_nonneg.mpr (lt_trans hmb hb.2).le)))
  have hh : 0≤shootingH b m ∧ shootingH b m≤N/(b-N) := by
    unfold shootingH
    exact ⟨div_nonneg hm0.le (sub_nonneg.mpr hmb.le),
      (div_le_div_iff₀ (sub_pos.mpr hmb) (sub_pos.mpr hNb)).mpr (by nlinarith [mul_nonneg hb.1.le (sub_nonneg.mpr hm'.2)])⟩
  have hX : 0≤X x ∧ X x≤1 := by unfold X; constructor <;> nlinarith [hx'.1,hx'.2,mul_nonneg hx'.1 (sub_nonneg.mpr hx'.2),sq_nonneg x]
  have hG : shootingG b H (c+χ*p) η m-shootingG b H (c+χ*q) η m =
      -χ*(p-q)/(η*M m*(b-m)) := by unfold shootingG activeF; field_simp [hd1.ne']; ring
  have hF : shootingF b (k+κ*p) m-shootingF b (k+κ*q) m = -κ*(p-q)*shootingH b m := by unfold shootingF; ring
  have hG' : |X x*shootingG b H (c+χ*p) η m-X x*shootingG b H (c+χ*q) η m|≤|χ| /(η*A*(1-N)*(b-N))*|p-q| := by
    rw [←mul_sub,hG,abs_mul,abs_of_nonneg hX.1,abs_div,abs_mul,abs_neg,abs_of_pos hd1]
    have hfrac : |χ| *|p-q| /(η*M m*(b-m))≤|χ| *|p-q| /(η*A*(1-N)*(b-N)) :=
      div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hd0 hden
    calc _ ≤ 1*(|χ| *|p-q| /(η*A*(1-N)*(b-N))) := mul_le_mul hX.2 hfrac (by positivity) zero_le_one
      _ = _ := by ring
  have hF' : |shootingF b (k+κ*p) m-x-(shootingF b (k+κ*q) m-x)|≤|κ| *(N/(b-N))*|p-q| := by
    rw [show shootingF b (k+κ*p) m-x-(shootingF b (k+κ*q) m-x) =
      shootingF b (k+κ*p) m-shootingF b (k+κ*q) m by ring,hF,abs_mul,abs_mul,abs_neg,abs_of_nonneg hh.1]
    calc _ ≤ |κ| *|p-q| *(N/(b-N)) := mul_le_mul_of_nonneg_left hh.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by ring
  change dist ((X x*shootingG b H (c+χ*p) η m,shootingF b (k+κ*p) m-x):ℝ×ℝ)
    (X x*shootingG b H (c+χ*q) η m,shootingF b (k+κ*q) m-x)≤_
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  constructor
  · exact le_trans hG' (by nlinarith [mul_nonneg (mul_nonneg (abs_nonneg κ) (div_nonneg hN0.le (sub_nonneg.mpr hNb.le))) (abs_nonneg (p-q))])
  · exact le_trans hF' (by nlinarith [mul_nonneg (div_nonneg (abs_nonneg χ) hd0.le) (abs_nonneg (p-q))])

end
end ViramelisIV
#print axioms ViramelisIV.param_shooting_contDiffAt
#print axioms ViramelisIV.param_shooting_difference
