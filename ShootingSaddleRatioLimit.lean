module
public import ShootingSaddleRatio
public import ShootingUnstableLinear
public import ShootingVariationalPartials

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_saddle_ratio_limit (x m : ℝ→ℝ) (a b l n H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b) (hk : k<shootingK0 b)
    (hη : 0<η) (hf : activeF b H c l=0) (hFn : shootingF b k n=1)
    (hcx : Continuous x) (hcm : Continuous m)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a n)
    (hxd : ∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (shootingW b k x m t) t)
    (hw : ∀ t>0,0<shootingW b k x m t)
    (hxlim : Tendsto x atTop (𝓝 1)) (hmlim : Tendsto m atTop (𝓝 n)) :
    Tendsto (fun t=>(n-m t)/(1-x t)) atTop
      (𝓝 (1/(shootingSlope b k n+shootingG b H c η n))) := by
  let y:=fun t=>(n-m (max t 0))/(1-x (max t 0))
  let A:=fun t=>shootingSecant b k n (m t)+x t*shootingG b H c η (m t)
  let α:=shootingSlope b k n+shootingG b H c η n
  let δ:=(shootingK0 b-k)/b
  have hn0 : 0<n := by linarith [ha.1,ha.2,hl.1]
  have hδ : 0<δ := div_pos (sub_pos.mpr hk) hb.1
  have hSlope : 0<shootingSlope b k n := by
    unfold shootingSlope
    exact div_pos (mul_pos (sub_pos.mpr hk) hb.1) (sq_pos_of_ne_zero (sub_ne_zero.mpr hl.2.ne'))
  have hg : 0<shootingG b H c η n := (shooting_g_sign b H c η n l hb hη ⟨hn0,hl.2⟩
    ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩ hf).2.1.mpr hl.1
  have hα : 0<α := add_pos hSlope hg
  have hsec : ContinuousAt (shootingSecant b k n) n := by
    have hc : Continuous (fun z:ℝ=>(b-n)*(b-z)) := by fun_prop
    exact (continuous_const : Continuous (fun _ : ℝ=>(shootingK0 b-k)*b)).continuousAt.div hc.continuousAt
      (mul_ne_zero (sub_ne_zero.mpr hl.2.ne') (sub_ne_zero.mpr hl.2.ne'))
  have hsec' : shootingSecant b k n n=shootingSlope b k n := by unfold shootingSecant shootingK0 shootingSlope; rw [pow_two]
  have hAlim : Tendsto A atTop (𝓝 α) := by
    have hh := (hsec.tendsto.comp hmlim).add (hxlim.mul ((shootingG_height_differentiable b H c η n hb ⟨hn0,hl.2⟩ hη).continuousAt.tendsto.comp hmlim))
    simpa only [A,α,Function.comp_apply,Pi.add_apply,Pi.mul_apply,hsec',one_mul] using hh
  have hyc : Continuous y := by
    have ht : Continuous (fun t:ℝ=>max t 0) := continuous_id.max continuous_const
    exact (continuous_const.sub (hcm.comp ht)).div (continuous_const.sub (hcx.comp ht))
      (fun z=>sub_ne_zero.mpr (hstate (max z 0) (le_max_right _ _)).1.2.ne')
  have hyder : ∀ t≥1,HasDerivAt y (A t*y t-1) t := by
    intro t ht
    have ht0 : 0<t := by linarith
    have hh := hstate t ht0.le
    have hd := shooting_saddle_ratio_derivative x m t b k n H c η hl.2.ne
      (lt_of_le_of_lt hh.2.2 hl.2).ne hh.1.2.ne hFn (hxd t ht0.le) (hmd t ht0.le)
    have hloc : y=ᶠ[𝓝 t] (fun z=>(n-m z)/(1-x z)) := by
      filter_upwards [Ioi_mem_nhds ht0] with z hz
      unfold y
      rw [max_eq_left hz.le]
    have hd' := hd.congr_of_eventuallyEq hloc
    convert hd' using 1
    unfold A y
    rw [max_eq_left ht0.le]
  have hybound : ∀ t≥1,0≤y t ∧ y t≤1/δ := by
    intro t ht
    have ht0 : 0<t := by linarith
    have hh := hstate t ht0.le
    have hx : 0<1-x t := sub_pos.mpr hh.1.2
    have hm : 0≤n-m t := sub_nonneg.mpr hh.2.2
    have hsec := shooting_secant_lower_bound b k n (m t) hb.1 hk ⟨hn0.le,hl.2⟩
      ⟨le_trans ha.1.le hh.2.1,lt_of_le_of_lt hh.2.2 hl.2⟩
    have he := shootingF_secant_exact b k n (m t) hl.2.ne (lt_of_le_of_lt hh.2.2 hl.2).ne
    rw [hFn] at he
    have hW := hw t ht0
    unfold shootingW at hW
    have h1:=mul_le_mul_of_nonneg_right hsec hm
    have h2 : δ*(n-m t)≤1-x t := by change δ≤shootingSecant b k n (m t) at hsec; linarith [h1,he]
    unfold y
    rw [max_eq_left ht0.le]
    exact ⟨div_nonneg hm hx.le,(div_le_div_iff₀ hx hδ).mpr (by nlinarith [h2])⟩
  have hY := bounded_unstable_linear_limit y A 1 0 (1/δ) α hα hAlim hybound hyc hyder
  apply hY.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  unfold y
  rw [max_eq_left ht]

end
end ViramelisIV
#print axioms ViramelisIV.shooting_saddle_ratio_limit
