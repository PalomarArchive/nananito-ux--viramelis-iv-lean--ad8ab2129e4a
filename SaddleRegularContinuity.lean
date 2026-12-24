module
public import SaddleRegularField

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem saddle_regular_field_contDiffAt (b n H c k η u y : ℝ)
    (hn : n<b) (hm : 0<n-u*y ∧ n-u*y<b) (hb : b<1) (hη : 0<η)
    (hden : saddleDenominator b n H c η u y≠0) :
    ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>saddleRegularField b n H c k η z.1 z.2) (u,y) := by
  let m:=fun z:ℝ×ℝ=>n-z.1*z.2
  have hmC : ContDiffAt ℝ 1 m (u,y) := by unfold m; fun_prop
  have hSecDen : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>(b-n)*(b-m z)) (u,y) := by unfold m; fun_prop
  have hSecDen0 : (b-n)*(b-m (u,y))≠0 := mul_ne_zero (sub_ne_zero.mpr hn.ne') (sub_ne_zero.mpr hm.2.ne')
  have hSec : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>shootingSecant b k n (m z)) (u,y) :=
    contDiffAt_const.div hSecDen hSecDen0
  have hGden : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>η*M (m z)*(b-m z)) (u,y) := by unfold M m; fun_prop
  have hGden0 : η*M (m (u,y))*(b-m (u,y))≠0 := by
    unfold M m
    exact (mul_pos (mul_pos hη (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb)))) (sub_pos.mpr hm.2)).ne'
  have hGnum : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>activeF b H c (m z)) (u,y) := by unfold activeF m; fun_prop
  have hG : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>shootingG b H c η (m z)) (u,y) := hGnum.div hGden hGden0
  have hN : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>saddleNumerator b n k z.1 z.2) (u,y) :=
    contDiffAt_const.sub (hSec.mul contDiffAt_snd)
  have hD : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>saddleDenominator b n H c η z.1 z.2) (u,y) :=
    (contDiffAt_const.sub contDiffAt_fst).mul hG
  exact (hN.div hD hden).sub contDiffAt_snd

theorem saddle_regular_D_continuousAt (b n H c k η u y : ℝ)
    (hn : n<b) (hm : 0<n-u*y ∧ n-u*y<b) (hb : b<1) (hη : 0<η)
    (hden : saddleDenominator b n H c η u y≠0) :
    ContinuousAt (fun z:ℝ×ℝ=>saddleRegularD b n H c k η z.1 z.2) (u,y) := by
  let m:=fun z:ℝ×ℝ=>n-z.1*z.2
  have hmC : Continuous m := by unfold m; fun_prop
  have hSecDen : Continuous (fun z:ℝ×ℝ=>(b-n)*(b-m z)) := by fun_prop
  have hSecDen0 : (b-n)*(b-m (u,y))≠0 := mul_ne_zero (sub_ne_zero.mpr hn.ne') (sub_ne_zero.mpr hm.2.ne')
  have hSec : ContinuousAt (fun z:ℝ×ℝ=>shootingSecant b k n (m z)) (u,y) :=
    continuousAt_const.div hSecDen.continuousAt hSecDen0
  have hSecDnum : Continuous (fun z:ℝ×ℝ=> -((shootingK0 b-k)*b*((b-n)*z.1))) := by fun_prop
  have hSecD : ContinuousAt (fun z:ℝ×ℝ=>saddleSecantD b n k z.1 z.2) (u,y) :=
    hSecDnum.continuousAt.div (hSecDen.pow 2).continuousAt (pow_ne_zero _ hSecDen0)
  have hGden : Continuous (fun z:ℝ×ℝ=>η*M (m z)*(b-m z)) := by unfold M m; fun_prop
  have hGden0 : η*M (m (u,y))*(b-m (u,y))≠0 := by
    unfold M m
    exact (mul_pos (mul_pos hη (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb)))) (sub_pos.mpr hm.2)).ne'
  have hGnum : Continuous (fun z:ℝ×ℝ=>activeF b H c (m z)) := by unfold activeF; fun_prop
  have hG : ContinuousAt (fun z:ℝ×ℝ=>shootingG b H c η (m z)) (u,y) := hGnum.continuousAt.div hGden.continuousAt hGden0
  have hGDnum : Continuous (fun z:ℝ×ℝ=> (b-m z)*(η*M (m z)*(b-m z))-activeF b H c (m z)*(η*((1-2*m z)*(b-m z)-M (m z)))) := by unfold activeF M; fun_prop
  have hGD : ContinuousAt (fun z:ℝ×ℝ=>shootingGD b H c η (m z)) (u,y) :=
    hGDnum.continuousAt.div (hGden.pow 2).continuousAt (pow_ne_zero _ hGden0)
  have hN : ContinuousAt (fun z:ℝ×ℝ=>saddleNumerator b n k z.1 z.2) (u,y) :=
    continuousAt_const.sub (hSec.mul continuous_snd.continuousAt)
  have hD : ContinuousAt (fun z:ℝ×ℝ=>saddleDenominator b n H c η z.1 z.2) (u,y) :=
    (continuousAt_const.sub continuous_fst.continuousAt).mul hG
  have hDN : ContinuousAt (fun z:ℝ×ℝ=> -(saddleSecantD b n k z.1 z.2*z.2+shootingSecant b k n (m z))) (u,y) :=
    ((hSecD.mul continuous_snd.continuousAt).add hSec).neg
  have hDD : ContinuousAt (fun z:ℝ×ℝ=> (1-z.1)*(-z.1)*shootingGD b H c η (m z)) (u,y) :=
    ((continuousAt_const.sub continuous_fst.continuousAt).mul continuous_fst.continuousAt.neg).mul hGD
  exact (((hDN.mul hD).sub (hN.mul hDD)).div (hD.pow 2) (pow_ne_zero _ hden)).sub continuousAt_const

end
end ViramelisIV
#print axioms ViramelisIV.saddle_regular_field_contDiffAt
#print axioms ViramelisIV.saddle_regular_D_continuousAt
