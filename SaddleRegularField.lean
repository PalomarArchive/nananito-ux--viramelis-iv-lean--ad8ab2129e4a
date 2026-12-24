module
public import ShootingSaddleRatioLimit

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

def shootingGD (b H c η m : ℝ) : ℝ :=
  ((b-m)*(η*M m*(b-m))-activeF b H c m*(η*((1-2*m)*(b-m)-M m)))/(η*M m*(b-m))^2

theorem shootingG_derivative_height (b H c η m : ℝ)
    (hb : 0<b ∧ b<1) (hm : 0<m ∧ m<b) (hη : 0<η) :
    HasDerivAt (shootingG b H c η) (shootingGD b H c η m) m := by
  have hn : HasDerivAt (activeF b H c) (b-m) m := by
    have hh := ((((hasDerivAt_id m).sub_const b).pow 2).div_const 2).const_sub H
    convert hh.sub_const c using 1
    · rfl
    · norm_num [id_eq]
  have hM : HasDerivAt M (1-2*m) m := by
    have hh := (hasDerivAt_id m).mul ((hasDerivAt_id m).const_sub 1)
    convert hh using 1
    · rfl
    · simp only [id_eq]
      ring
  have hd : HasDerivAt (fun z=>η*M z*(b-z)) (η*((1-2*m)*(b-m)-M m)) m := by
    convert (hM.const_mul η).mul ((hasDerivAt_id m).const_sub b) using 1
    · rfl
    · simp only [id_eq]; ring
  have hden : η*M m*(b-m)≠0 := by unfold M; exact (mul_pos (mul_pos hη (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb.2)))) (sub_pos.mpr hm.2)).ne'
  exact hn.div hd hden

def saddleNumerator (b n k u y : ℝ) : ℝ := 1-shootingSecant b k n (n-u*y)*y

def saddleDenominator (b n H c η u y : ℝ) : ℝ := (1-u)*shootingG b H c η (n-u*y)

def saddleRegularField (b n H c k η u y : ℝ) : ℝ :=
  saddleNumerator b n k u y/saddleDenominator b n H c η u y-y

def saddleSecantD (b n k u y : ℝ) : ℝ :=
  -((shootingK0 b-k)*b*((b-n)*u))/((b-n)*(b-(n-u*y)))^2

def saddleRegularD (b n H c k η u y : ℝ) : ℝ :=
  ((-(saddleSecantD b n k u y*y+shootingSecant b k n (n-u*y)))*saddleDenominator b n H c η u y -
    saddleNumerator b n k u y*((1-u)*(-u)*shootingGD b H c η (n-u*y)))/
      (saddleDenominator b n H c η u y)^2-1

theorem saddle_secant_derivative_y (b n k u y : ℝ) (hn : n<b) (hm : n-u*y<b) :
    HasDerivAt (fun z=>shootingSecant b k n (n-u*z)) (saddleSecantD b n k u y) y := by
  have hmD : HasDerivAt (fun z=>b-(n-u*z)) u y := by
    convert (((hasDerivAt_id y).const_mul u).const_sub n).const_sub b using 1
    · rfl
    · ring
  have hden := hmD.const_mul (b-n)
  have he := (hasDerivAt_const y ((shootingK0 b-k)*b)).div hden
    (mul_ne_zero (sub_ne_zero.mpr hn.ne') (sub_ne_zero.mpr hm.ne'))
  convert he using 1
  · rfl
  · unfold saddleSecantD; ring

theorem saddle_regular_field_derivative_y (b n H c k η u y : ℝ)
    (hb : 0<b ∧ b<1) (hn : n<b) (hm : 0<n-u*y ∧ n-u*y<b)
    (hη : 0<η) (hden : saddleDenominator b n H c η u y≠0) :
    HasDerivAt (saddleRegularField b n H c k η u) (saddleRegularD b n H c k η u y) y := by
  have hsec:=saddle_secant_derivative_y b n k u y hn hm.2
  have hnum : HasDerivAt (saddleNumerator b n k u) (-(saddleSecantD b n k u y*y+shootingSecant b k n (n-u*y))) y := by
    convert (hsec.mul (hasDerivAt_id y)).const_sub 1 using 1
    · rfl
    · rw [mul_one,id_eq]
  have hmy : HasDerivAt (fun z=>n-u*z) (-u) y := by
    convert ((hasDerivAt_id y).const_mul u).const_sub n using 1
    · rfl
    · ring
  have hG := (shootingG_derivative_height b H c η (n-u*y) hb hm hη).comp y hmy
  have hd : HasDerivAt (saddleDenominator b n H c η u) ((1-u)*(-u)*shootingGD b H c η (n-u*y)) y := by
    convert hG.const_mul (1-u) using 1
    · rfl
    · ring
  convert (hnum.div hd hden).sub (hasDerivAt_id y) using 1
  · rfl
  · rfl

theorem saddle_regular_zero_coordinate (b n H c k η y : ℝ) :
    saddleRegularField b n H c k η 0 y =
      (1-shootingSlope b k n*y)/shootingG b H c η n-y := by
  unfold saddleRegularField saddleNumerator saddleDenominator shootingSecant shootingSlope shootingK0
  simp only [zero_mul,sub_zero,one_mul,pow_two]

theorem saddle_regular_D_zero_coordinate (b n H c k η y : ℝ)
    (hg : shootingG b H c η n≠0) :
    saddleRegularD b n H c k η 0 y= -(shootingSlope b k n/shootingG b H c η n)-1 := by
  unfold saddleRegularD saddleSecantD saddleDenominator shootingSecant shootingSlope shootingK0
  simp only [zero_mul,mul_zero,neg_zero,zero_div,sub_zero,zero_add,one_mul,pow_two]
  field_simp [hg]

end
end ViramelisIV
#print axioms ViramelisIV.shootingG_derivative_height
#print axioms ViramelisIV.saddle_secant_derivative_y
#print axioms ViramelisIV.saddle_regular_field_derivative_y
#print axioms ViramelisIV.saddle_regular_zero_coordinate
#print axioms ViramelisIV.saddle_regular_D_zero_coordinate
