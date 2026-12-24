module
public import TripleContractingBox
public import SaddleAncientGraph

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

def saddleFamilyField (a b H c k η κ χ : ℝ) (z : ℝ×ℝ×ℝ) : ℝ :=
  saddleRegularField b (shootingN a (k+κ*z.1)) H (c+χ*z.1) (k+κ*z.1) η z.2.1 z.2.2

theorem saddle_family_contDiffAt_base (a b H c k η κ χ y : ℝ)
    (hk : k<1) (hn : 0<shootingN a k ∧ shootingN a k<b)
    (hb : b<1) (hη : 0<η) (hg : 0<shootingG b H c η (shootingN a k)) :
    ContDiffAt ℝ 1 (saddleFamilyField a b H c k η κ χ) (0,0,y) := by
  let z0 : ℝ×ℝ×ℝ := (0,0,y)
  let K:=fun z:ℝ×ℝ×ℝ=>k+κ*z.1
  let C:=fun z:ℝ×ℝ×ℝ=>c+χ*z.1
  let N:=fun z:ℝ×ℝ×ℝ=>shootingN a (K z)
  let m:=fun z:ℝ×ℝ×ℝ=>N z-z.2.1*z.2.2
  have hK : ContDiffAt ℝ 1 K z0 := by unfold K; fun_prop
  have hC : ContDiffAt ℝ 1 C z0 := by unfold C; fun_prop
  have hK0 : K z0=k := by simp [K,z0]
  have hC0 : C z0=c := by simp [C,z0]
  have hNden : ContDiffAt ℝ 1 (fun z=>2*(1-K z)) z0 := by fun_prop
  have hN : ContDiffAt ℝ 1 N z0 := contDiffAt_const.div hNden (by rw [hK0]; exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hk.ne'))
  have hN0 : N z0=shootingN a k := by unfold N; rw [hK0]
  have hm : ContDiffAt ℝ 1 m z0 := by unfold m; fun_prop
  have hm0 : m z0=shootingN a k := by unfold m; rw [hN0]; simp [z0]
  have hSDen : ContDiffAt ℝ 1 (fun z=>(b-N z)*(b-m z)) z0 := by fun_prop
  have hSDen0 : (b-N z0)*(b-m z0)≠0 := by rw [hN0,hm0]; exact mul_ne_zero (sub_ne_zero.mpr hn.2.ne') (sub_ne_zero.mpr hn.2.ne')
  have hSNum : ContDiffAt ℝ 1 (fun z=>(shootingK0 b-K z)*b) z0 := by fun_prop
  have hS : ContDiffAt ℝ 1 (fun z=>shootingSecant b (K z) (N z) (m z)) z0 := hSNum.div hSDen hSDen0
  have hGden : ContDiffAt ℝ 1 (fun z=>η*M (m z)*(b-m z)) z0 := by unfold M; fun_prop
  have hGden0 : η*M (m z0)*(b-m z0)≠0 := by
    rw [hm0]; unfold M
    exact (mul_pos (mul_pos hη (mul_pos hn.1 (sub_pos.mpr (lt_trans hn.2 hb)))) (sub_pos.mpr hn.2)).ne'
  have hgNum : ContDiffAt ℝ 1 (fun z=>activeF b H (C z) (m z)) z0 := by unfold activeF; fun_prop
  have hG : ContDiffAt ℝ 1 (fun z=>shootingG b H (C z) η (m z)) z0 := hgNum.div hGden hGden0
  have hNum : ContDiffAt ℝ 1 (fun z=>1-shootingSecant b (K z) (N z) (m z)*z.2.2) z0 := by fun_prop
  have hDen : ContDiffAt ℝ 1 (fun z=>(1-z.2.1)*shootingG b H (C z) η (m z)) z0 := by fun_prop
  have hDen0 : (1-z0.2.1)*shootingG b H (C z0) η (m z0)≠0 := by rw [hC0,hm0]; simpa [z0] using hg.ne'
  exact (hNum.div hDen hDen0).sub (contDiffAt_snd.comp z0 contDiffAt_snd)

theorem saddle_family_base_eq (a b H c k η κ χ u y : ℝ) :
    saddleFamilyField a b H c k η κ χ (0,u,y)=saddleRegularField b (shootingN a k) H c k η u y := by
  unfold saddleFamilyField
  simp only [mul_zero,add_zero]

theorem saddle_family_common_box (a b H c k η κ χ : ℝ)
    (hb : 0<b ∧ b<1) (hk : k<shootingK0 b) (hk1 : k<1)
    (hn : 0<shootingN a k ∧ shootingN a k<b) (hη : 0<η) (hg : 0<shootingG b H c η (shootingN a k)) :
    let n:=shootingN a k
    let y0:=1/(shootingSlope b k n+shootingG b H c η n)
    let α:=shootingSlope b k n/shootingG b H c η n+1
    let F:=saddleFamilyField a b H c k η κ χ
    ∃ ρ ε r,0<ρ ∧ 0<ε ∧ ε<1 ∧ 0<r ∧ r<y0 ∧ 0<α ∧
      (∀ z∈regularParameterBox ρ ε (y0-r) (y0+r),ContDiffAt ℝ 1 F z) ∧
      (∀ z∈regularParameterBox ρ ε (y0-r) (y0+r),partialY F z.1 z.2.1 z.2.2≤ -(α/2)) ∧
      (∀ p∈Icc (-ρ) ρ,∀ u∈Icc 0 ε,0<F (p,u,y0-r) ∧ F (p,u,y0+r)<0) ∧
      ∀ p∈Icc (-ρ) ρ,∀ u∈Icc 0 ε,∀ y∈Icc (y0-r) (y0+r),∀ z∈Icc (y0-r) (y0+r),
        (y-z)*(F (p,u,y)-F (p,u,z))≤ -(α/2)*(y-z)^2 := by
  dsimp only
  let n:=shootingN a k
  let y0:=1/(shootingSlope b k n+shootingG b H c η n)
  let α:=shootingSlope b k n/shootingG b H c η n+1
  let F:=saddleFamilyField a b H c k η κ χ
  have hS : 0<shootingSlope b k n := by unfold shootingSlope; exact div_pos (mul_pos (sub_pos.mpr hk) hb.1) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn.2.ne'))
  have hy0 : 0<y0 := div_pos zero_lt_one (add_pos hS hg)
  have hα : 0<α := by unfold α; linarith [div_pos hS hg]
  have hCD0 : ContDiffAt ℝ 1 F (0,0,y0) := saddle_family_contDiffAt_base a b H c k η κ χ y0 hk1 hn hb.2 hη hg
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hCD0.eventually (by norm_num))
  have h0 : ∀ y,|y-y0|<d → F (0,0,y)= -α*(y-y0) := by
    intro y _
    unfold F α y0
    rw [saddle_family_base_eq,saddle_regular_zero_coordinate]
    change (1-shootingSlope b k n*y)/shootingG b H c η n-y= -(shootingSlope b k n/shootingG b H c η n+1)*(y-1/(shootingSlope b k n+shootingG b H c η n))
    have hg' : 0<shootingG b H c η n := hg
    field_simp [hg'.ne',(add_pos hS hg').ne']
    ring
  have hD0 : partialY F 0 0 y0= -α := by
    have hh := triple_height_derivative F 0 0 y0 hCD0
    have he : (fun y=>F (0,0,y))=saddleRegularField b n H c k η 0 := by funext y; exact saddle_family_base_eq a b H c k η κ χ 0 y
    rw [he] at hh
    have hden : saddleDenominator b n H c η 0 y0≠0 := by unfold saddleDenominator; simpa using hg.ne'
    have h := (saddle_regular_field_derivative_y b n H c k η 0 y0 hb hn.2
      (by simpa only [zero_mul,sub_zero] using hn) hη hden).unique hh
    rw [saddle_regular_D_zero_coordinate b n H c k η y0 hg.ne'] at h
    unfold α
    linarith
  obtain ⟨ρ,ε,r,hρ,hε,hε1,hr,hr0,hsub,hD,hwall,hcon⟩ :=
    triple_common_contracting_box F y0 α d hy0 hα hd (fun z hz=>hball hz) h0 hD0
  exact ⟨ρ,ε,r,hρ,hε,hε1,hr,hr0,hα,fun z hz=>hball (hsub hz),hD,hwall,hcon⟩

end
end ViramelisIV
#print axioms ViramelisIV.saddle_family_contDiffAt_base
#print axioms ViramelisIV.saddle_family_base_eq
#print axioms ViramelisIV.saddle_family_common_box
