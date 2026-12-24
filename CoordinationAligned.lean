module
public import CoordinationGeneral

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem coordination_above_general (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ) (hs : p<x s ∧ q<y s)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t) :
    Tendsto x atTop (𝓝 1) ∧ Tendsto y atTop (𝓝 1) := by
  have hsign : ∀ t≥s,p<x t ∧ q<y t :=
    fun t ht=>(coordination_aligned_signs x y s γ p q hg hstate hxd hyd t ht).1 hs
  have hxmono : MonotoneOn x (Ici s) := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with he|hl
    · simp [he]
    apply (derivative_positive_endpoint x (fun t=>coordXVel γ (γ*q) (x t) (y t)) a b hl
      (fun z hz=>(hxd z (le_trans ha hz.1)).continuousAt.continuousWithinAt)
      (fun z hz=>hxd z (le_trans ha hz.1.le)) ?_).le
    intro t ht
    have hh := hstate t (le_trans ha ht.1.le)
    unfold coordXVel X
    exact mul_pos (mul_pos hh.1.1 (sub_pos.mpr hh.1.2)) (sub_pos.mpr (mul_lt_mul_of_pos_left (hsign t (le_trans ha ht.1.le)).2 hg))
  have hymono : MonotoneOn y (Ici s) := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with he|hl
    · simp [he]
    apply (derivative_positive_endpoint y (fun t=>coordXVel γ (γ*p) (y t) (x t)) a b hl
      (fun z hz=>(hyd z (le_trans ha hz.1)).continuousAt.continuousWithinAt)
      (fun z hz=>hyd z (le_trans ha hz.1.le)) ?_).le
    intro t ht
    have hh := hstate t (le_trans ha ht.1.le)
    unfold coordXVel X
    exact mul_pos (mul_pos hh.2.1 (sub_pos.mpr hh.2.2)) (sub_pos.mpr (mul_lt_mul_of_pos_left (hsign t (le_trans ha ht.1.le)).1 hg))
  constructor
  · apply logit_growth_limit_one x (fun t=>γ*y t-γ*q) s (γ*y s-γ*q)
      (sub_pos.mpr (mul_lt_mul_of_pos_left hs.2 hg)) (fun t ht=>(hstate t ht).1) hxd
    intro t ht
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (hymono (show s∈Ici s by simp) ht ht) hg.le) _
  · apply logit_growth_limit_one y (fun t=>γ*x t-γ*p) s (γ*x s-γ*p)
      (sub_pos.mpr (mul_lt_mul_of_pos_left hs.1 hg)) (fun t ht=>(hstate t ht).2) hyd
    intro t ht
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (hxmono (show s∈Ici s by simp) ht ht) hg.le) _

theorem coordination_below_general (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ) (hs : x s<p ∧ y s<q)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  let u:=fun t=>1-x t
  let w:=fun t=>1-y t
  have hstate' : ∀ t≥s,(0<u t ∧ u t<1) ∧ (0<w t ∧ w t<1) := by
    intro t ht
    have hh:=hstate t ht
    dsimp [u,w]
    exact ⟨⟨by linarith [hh.1.2],by linarith [hh.1.1]⟩,⟨by linarith [hh.2.2],by linarith [hh.2.1]⟩⟩
  have hu : ∀ t≥s,HasDerivAt u (coordXVel γ (γ*(1-q)) (u t) (w t)) t := by
    intro t ht
    convert (hxd t ht).const_sub 1 using 1
    unfold u w coordXVel X
    ring
  have hw : ∀ t≥s,HasDerivAt w (coordXVel γ (γ*(1-p)) (w t) (u t)) t := by
    intro t ht
    convert (hyd t ht).const_sub 1 using 1
    unfold u w coordXVel X
    ring
  have h := coordination_above_general u w s γ (1-p) (1-q) hg (by dsimp [u,w]; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩) hstate' hu hw
  constructor
  · have hh := (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1:ℝ)) atTop (𝓝 1)).sub h.1
    convert hh using 1
    · funext t; dsimp [u]; ring
    · norm_num
  · have hh := (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1:ℝ)) atTop (𝓝 1)).sub h.2
    convert hh using 1
    · funext t; dsimp [w]; ring
    · norm_num

theorem entropy_sublevel_interior (p V : ℝ) (hp : 0<p ∧ p<1) :
    ∃ δ>0, ∀ x, (0<x ∧ x<1) → binaryEntropyGap p x≤V → δ≤X x := by
  let A:=p*Real.log p+(1-p)*Real.log (1-p)-V
  let a:=Real.exp (A/p)
  let b:=Real.exp (A/(1-p))
  refine ⟨a*b,mul_pos (Real.exp_pos _) (Real.exp_pos _),?_⟩
  intro x hx hV
  have h1 := (Real.log_nonpos hx.1.le hx.2.le)
  have h2 := (Real.log_nonpos (sub_nonneg.mpr hx.2.le) (by linarith [hx.1]))
  have hAx : A≤p*Real.log x := by
    unfold A
    unfold binaryEntropyGap at hV
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2.le) h2]
  have hAy : A≤(1-p)*Real.log (1-x) := by
    unfold A
    unfold binaryEntropyGap at hV
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.1.le h1]
  have ha : a≤x := by
    unfold a
    rw [← Real.log_le_log_iff (Real.exp_pos _) hx.1,Real.log_exp,div_le_iff₀ hp.1]
    linarith
  have hb : b≤1-x := by
    unfold b
    rw [← Real.log_le_log_iff (Real.exp_pos _) (sub_pos.mpr hx.2),Real.log_exp,div_le_iff₀ (sub_pos.mpr hp.2)]
    linarith
  unfold X
  exact mul_le_mul ha hb (Real.exp_pos _).le hx.1.le

end
end ViramelisIV
#print axioms ViramelisIV.coordination_above_general
#print axioms ViramelisIV.coordination_below_general
#print axioms ViramelisIV.entropy_sublevel_interior
