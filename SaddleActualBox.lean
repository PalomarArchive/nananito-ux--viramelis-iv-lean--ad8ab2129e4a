module
public import SaddleRegularContinuity
public import RegularSingularBox

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem saddle_actual_contracting_box (b n l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (hl : 0<l ∧ l<n ∧ n<b) (hk : k<shootingK0 b)
    (hη : 0<η) (hf : activeF b H c l=0) :
    let y0:=1/(shootingSlope b k n+shootingG b H c η n)
    let α:=shootingSlope b k n/shootingG b H c η n+1
    ∃ ε r,0<ε ∧ ε<1 ∧ 0<r ∧ r<y0 ∧ 0<α ∧
      (∀ u∈Icc 0 ε,∀ y∈Icc (y0-r) (y0+r), l<n-u*y ∧ n-u*y<b ∧
        0<saddleDenominator b n H c η u y) ∧
      (∀ u∈Icc 0 ε,0<saddleRegularField b n H c k η u (y0-r) ∧ saddleRegularField b n H c k η u (y0+r)<0) ∧
      ∀ u∈Icc 0 ε,∀ p∈Icc (y0-r) (y0+r),∀ q∈Icc (y0-r) (y0+r),
        (p-q)*(saddleRegularField b n H c k η u p-saddleRegularField b n H c k η u q)≤ -(α/2)*(p-q)^2 := by
  dsimp only
  let y0:=1/(shootingSlope b k n+shootingG b H c η n)
  let α:=shootingSlope b k n/shootingG b H c η n+1
  let F:=saddleRegularField b n H c k η
  let D:=saddleRegularD b n H c k η
  have hn : 0<n ∧ n<b := ⟨lt_trans hl.1 hl.2.1,hl.2.2⟩
  have hS : 0<shootingSlope b k n := by unfold shootingSlope; exact div_pos (mul_pos (sub_pos.mpr hk) hb.1) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn.2.ne'))
  have hG : 0<shootingG b H c η n :=
    (shooting_g_sign b H c η n l hb hη hn ⟨hl.1,lt_trans hl.2.1 hl.2.2⟩ hf).2.1.mpr hl.2.1
  have hy0 : 0<y0 := div_pos zero_lt_one (add_pos hS hG)
  have hα : 0<α := by unfold α; linarith [div_pos hS hG]
  have hF0 : ∀ y,F 0 y= -α*(y-y0) := by
    intro y
    unfold F α y0
    rw [saddle_regular_zero_coordinate]
    field_simp [hG.ne',(add_pos hS hG).ne']
    ring
  have hD0 : D 0 y0= -α := by
    unfold D α
    rw [saddle_regular_D_zero_coordinate b n H c k η y0 hG.ne']
    ring
  have hden0 (y : ℝ) : saddleDenominator b n H c η 0 y≠0 := by
    unfold saddleDenominator
    simpa only [zero_mul,sub_zero,one_mul] using hG.ne'
  have hFc : ∀ y,ContinuousAt (fun z:ℝ×ℝ=>F z.1 z.2) (0,y) := by
    intro y
    exact (saddle_regular_field_contDiffAt b n H c k η 0 y hn.2 (by simpa only [zero_mul,sub_zero] using hn)
      hb.2 hη (hden0 y)).continuousAt
  have hDc : ContinuousAt (fun z:ℝ×ℝ=>D z.1 z.2) (0,y0) :=
    saddle_regular_D_continuousAt b n H c k η 0 y0 hn.2 (by simpa only [zero_mul,sub_zero] using hn)
      hb.2 hη (hden0 y0)
  have hmC : Continuous (fun z:ℝ×ℝ=>n-z.1*z.2) := by fun_prop
  have hmnear : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,y0),n-z.1*z.2∈Ioo l b := hmC.continuousAt
    (Ioo_mem_nhds (show l<n-0*y0 by simpa only [zero_mul,sub_zero] using hl.2.1)
      (show n-0*y0<b by simpa only [zero_mul,sub_zero] using hn.2))
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hmnear
  let d0:=min d (1/2)
  have hd0 : 0<d0 := lt_min hd (by norm_num)
  have hGeo (u y : ℝ) (hu : |u|<d0) (hy : |y-y0|<d0) :
      l<n-u*y ∧ n-u*y<b ∧ 0<saddleDenominator b n H c η u y := by
    have hh : (u,y)∈Metric.ball (0,y0) d := by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
      exact ⟨lt_of_lt_of_le hu (min_le_left _ _),lt_of_lt_of_le hy (min_le_left _ _)⟩
    have hm : n-u*y∈Ioo l b := hball hh
    have h' := (abs_lt.mp hu).2
    have hG' := (shooting_g_sign b H c η (n-u*y) l hb hη ⟨lt_trans hl.1 hm.1,hm.2⟩
      ⟨hl.1,lt_trans hl.2.1 hl.2.2⟩ hf).2.1.mpr hm.1
    exact ⟨hm.1,hm.2,mul_pos (by linarith [min_le_right d (1/2)]) hG'⟩
  have hder : ∀ u y,|u|<d0 → |y-y0|<d0 → HasDerivAt (F u) (D u y) y := by
    intro u y hu hy
    have hh := hGeo u y hu hy
    exact saddle_regular_field_derivative_y b n H c k η u y hb hn.2 ⟨lt_trans hl.1 hh.1,hh.2.1⟩ hη hh.2.2.ne'
  obtain ⟨ε,r,hε,hε1,hr,hr0,hεD0,hrD0,hwall,hcon⟩ := regular_singular_contracting_box F D y0 α d0 hy0 hα hd0 hF0 hD0 hFc hDc hder
  refine ⟨ε,r,hε,hε1,hr,hr0,hα,?_,hwall,hcon⟩
  intro u hu y hy
  exact hGeo u y (by rw [abs_of_nonneg hu.1]; exact lt_of_le_of_lt hu.2 hεD0)
    (abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)

end
end ViramelisIV
#print axioms ViramelisIV.saddle_actual_contracting_box
