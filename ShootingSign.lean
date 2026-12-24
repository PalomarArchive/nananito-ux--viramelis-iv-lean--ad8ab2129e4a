module
public import ActiveLowerComplete
public import ShootingCalculus

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_h_strictMono (b : ℝ) (hb : 0<b) :
    StrictMonoOn (shootingH b) (Ioo 0 b) := by
  intro u hu v hv huv
  unfold shootingH
  apply (div_lt_div_iff₀ (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)).mpr
  nlinarith [mul_pos hb (sub_pos.mpr huv)]

theorem shooting_pair_sign (x k0 s Eminus Eplus hminus hplus hl : ℝ)
    (hx : 0<x ∧ x≤s) (hs : 1/2<s ∧ s<1) (hk0 : 1/2≤k0)
    (hE : 0<Eplus ∧ Eplus<Eminus) (hh : hminus<hl ∧ hl<hplus) (hl0 : 0<hl)
    (hweighted : x≤k0 → Eminus*hminus≤Eplus*hplus) :
    0 < Eplus*hplus-Eminus*hminus + (hl/X s)*X x*(Eminus-Eplus) := by
  have hXs : 0<X s := by unfold X; exact mul_pos (by linarith [hs.1]) (sub_pos.mpr hs.2)
  have hXx : 0<X x := by unfold X; exact mul_pos hx.1 (sub_pos.mpr (lt_of_le_of_lt hx.2 hs.2))
  have hlam : 0<hl/X s := div_pos hl0 hXs
  have hd : 0<Eminus-Eplus := sub_pos.mpr hE.2
  by_cases h : x≤k0
  · have hpos := mul_pos (mul_pos hlam hXx) hd
    linarith [hweighted h]
  · have hxhalf : 1/2<x := lt_of_le_of_lt hk0 (lt_of_not_ge h)
    have hXX : X s≤X x := by
      unfold X
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤s+x-1 by linarith [hs.1])]
    have hlamX : hl≤(hl/X s)*X x := by
      have hh := mul_le_mul_of_nonneg_left hXX hlam.le
      rwa [div_mul_cancel₀ _ hXs.ne'] at hh
    have h₁ := mul_le_mul_of_nonneg_right hlamX hd.le
    have h₂ := mul_pos hE.1 (sub_pos.mpr hh.2)
    have h₃ := mul_pos (lt_trans hE.1 hE.2) (sub_pos.mpr hh.1)
    nlinarith

theorem shooting_unpaired_sign (x s E h hl : ℝ)
    (hs : 1/2<s ∧ s<1) (hx : s<x ∧ x<1) (hE : 0<E)
    (hh : hl<h) (hl0 : 0<hl) :
    0<E*(h-(hl/X s)*X x) := by
  have hXs : 0<X s := by unfold X; exact mul_pos (by linarith [hs.1]) (sub_pos.mpr hs.2)
  have hlam : 0<hl/X s := div_pos hl0 hXs
  have hXX : X x<X s := by
    unfold X
    nlinarith [mul_pos (sub_pos.mpr hx.1) (show 0<s+x-1 by linarith [hs.1,hx.1])]
  have hlamX := mul_lt_mul_of_pos_left hXX hlam
  rw [div_mul_cancel₀ _ hXs.ne'] at hlamX
  exact mul_pos hE (by linarith)

theorem shooting_E_antitone (E m : ℝ→ℝ) (b k s t : ℝ)
    (hst : s<t) (hb : 0<b) (hk : k<1/(2*b))
    (hstate : ∀ v∈Ioo s t, 0<E v ∧ m v<b)
    (hc : ContinuousOn E (Icc s t))
    (hEd : ∀ v∈Ioo s t,HasDerivAt E (-E v*shootingSlope b k (m v)) v) :
    E t<E s := by
  apply derivative_negative_endpoint E _ s t hst hc hEd
  intro v hv
  have hh := hstate v hv
  have hS : 0<shootingSlope b k (m v) := by
    unfold shootingSlope
    exact div_pos (mul_pos (sub_pos.mpr hk) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hh.2.ne'))
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hh.1) hS

theorem shooting_Eh_monotone (E x m : ℝ→ℝ) (b k s t : ℝ)
    (hst : s<t) (hb : 0<b) 
    (hstate : ∀ v∈Ioo s t, 0≤E v ∧ m v<b ∧ x v≤1/(2*b))
    (hc : ContinuousOn (fun v=>E v*shootingH b (m v)) (Icc s t))
    (hmd : ∀ v∈Ioo s t,HasDerivAt m (shootingF b k (m v)-x v) v)
    (hEd : ∀ v∈Ioo s t,HasDerivAt E (-E v*shootingSlope b k (m v)) v) :
    E s*shootingH b (m s)≤E t*shootingH b (m t) := by
  have h := derivative_nonpositive_endpoint (fun v=>-(E v*shootingH b (m v)))
    (fun v=>-(E v*(b/(b-m v)^2)*(1/(2*b)-x v))) s t hst hc.neg
    (by intro v hv; exact (shooting_variation_h x m E v b k (hstate v hv).2.1.ne (hmd v hv) (hEd v hv)).neg)
    (by intro v hv
        have hh := hstate v hv
        exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hh.1 (div_nonneg hb.le (sq_nonneg _))) (sub_nonneg.mpr hh.2.2)))
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.shooting_h_strictMono
#print axioms ViramelisIV.shooting_pair_sign
#print axioms ViramelisIV.shooting_unpaired_sign
#print axioms ViramelisIV.shooting_E_antitone
#print axioms ViramelisIV.shooting_Eh_monotone
