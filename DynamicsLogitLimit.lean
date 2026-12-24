module
public import DynamicsStrip
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


open Filter Set
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem logit_strictMono_unit : StrictMonoOn logit (Ioo (0:ℝ) 1) := by
  intro x hx y hy hxy
  unfold logit
  have h1 := Real.log_lt_log hx.1 hxy
  have h2 := Real.log_lt_log (sub_pos.mpr hy.2) (show 1-y<1-x by linarith)
  linarith

theorem logit_growth_lower (x v : ℝ→ℝ) (s δ : ℝ)
    (hstate : ∀ t≥s, 0<x t ∧ x t<1)
    (hxd : ∀ t≥s, HasDerivAt x (X (x t)*v t) t)
    (hv : ∀ t≥s, δ≤v t) (t : ℝ) (ht : s≤t) :
    logit (x s)+δ*(t-s) ≤ logit (x t) := by
  by_cases h : s=t
  · subst t
    simp
  · apply upward_logit_growth x v s t δ (lt_of_le_of_ne ht h)
    · intro a ha
      have hh := logit_derivative_along x a (v a) (hstate a ha.1) (hxd a ha.1)
      exact (hh.sub ((hasDerivAt_id a).const_mul δ)).continuousAt.continuousWithinAt
    · exact fun a ha=>hstate a ha.1.le
    · exact fun a ha=>hxd a ha.1.le
    · exact fun a ha=>hv a ha.1.le

theorem logit_growth_limit_one (x v : ℝ→ℝ) (s δ : ℝ) (hδ : 0<δ)
    (hstate : ∀ t≥s, 0<x t ∧ x t<1)
    (hxd : ∀ t≥s, HasDerivAt x (X (x t)*v t) t)
    (hv : ∀ t≥s, δ≤v t) :
    Tendsto x atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases h : a≤0
    · filter_upwards [eventually_ge_atTop s] with t ht
      exact lt_of_le_of_lt h (hstate t ht).1
    · have hpos : 0<a := lt_of_not_ge h
      let T := max s (s+(logit a-logit (x s)+1)/δ)
      filter_upwards [eventually_ge_atTop T] with t ht
      have hts : s≤t := le_trans (le_max_left _ _) ht
      have hT : s+(logit a-logit (x s)+1)/δ≤t := le_trans (le_max_right _ _) ht
      have hK : logit a-logit (x s)+1≤δ*(t-s) := by
        have hK' : (logit a-logit (x s)+1)/δ≤t-s := by linarith
        have hK'' := (div_le_iff₀ hδ).mp hK'
        nlinarith
      have hg := logit_growth_lower x v s δ hstate hxd hv t hts
      have hh : logit a<logit (x t) := by linarith
      by_contra hn
      push Not at hn
      have hx := hstate t hts
      have hle := logit_strictMono_unit.monotoneOn (show x t∈Ioo 0 1 from hx) (show a∈Ioo 0 1 from ⟨hpos,ha⟩) hn
      linarith
  · intro a ha
    filter_upwards [eventually_ge_atTop s] with t ht
    exact lt_trans (hstate t ht).2 ha

theorem logit_decay_limit_zero (x v : ℝ→ℝ) (s δ : ℝ) (hδ : 0<δ)
    (hstate : ∀ t≥s, 0<x t ∧ x t<1)
    (hxd : ∀ t≥s, HasDerivAt x (X (x t)*v t) t)
    (hv : ∀ t≥s, v t≤-δ) :
    Tendsto x atTop (𝓝 0) := by
  let y := fun t=>1-x t
  have hy : ∀ t≥s, 0<y t ∧ y t<1 := by intro t ht; dsimp [y]; have hh := hstate t ht; constructor <;> linarith [hh.1,hh.2]
  have hyd : ∀ t≥s, HasDerivAt y (X (y t)*(-v t)) t := by
    intro t ht
    have hh := (hxd t ht).const_sub 1
    convert hh using 1
    unfold X y
    ring
  have hyl := logit_growth_limit_one y (fun t=>-v t) s δ hδ hy hyd (fun t ht=>by linarith [hv t ht])
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).sub hyl
  have hx : (fun t=>1-y t)=x := by funext t; simp [y]
  change Tendsto (fun t=>1-y t) atTop (𝓝 (1-1)) at h
  rw [hx,sub_self] at h
  exact h

theorem adversarial_route_convergence (x y : ℝ→ℝ) (s γ cx cy h : ℝ)
    (hg : 0<γ) (hc : cx<h) (hcy : cy<γ)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s, HasDerivAt x (X (x t)*(γ*y t+h-cx)) t)
    (hyd : ∀ t≥s, HasDerivAt y (X (y t)*(γ*x t-cy)) t) :
    Tendsto x atTop (𝓝 1) ∧ Tendsto y atTop (𝓝 1) := by
  have hx := logit_growth_limit_one x (fun t=>γ*y t+h-cx) s (h-cx) (sub_pos.mpr hc)
    (fun t ht=>(hstate t ht).1) hxd (fun t ht=>by nlinarith [mul_nonneg hg.le (hstate t ht).2.1.le])
  refine ⟨hx,?_⟩
  let d := (γ-cy)/2
  have hd : 0<d := by dsimp [d]; linarith
  have he : (cy+d)/γ<1 := (div_lt_iff₀ hg).mpr (by dsimp [d]; linarith)
  obtain ⟨s0,hs0⟩ := eventually_atTop.1 ((tendsto_order.mp hx).1 ((cy+d)/γ) he)
  let s1:=max s s0
  apply logit_growth_limit_one y (fun t=>γ*x t-cy) s1 d hd
  · exact fun t ht=>(hstate t (le_trans (le_max_left _ _) ht)).2
  · exact fun t ht=>hyd t (le_trans (le_max_left _ _) ht)
  · intro t ht
    have h := hs0 t (le_trans (le_max_right _ _) ht)
    have hh := (div_lt_iff₀ hg).mp h
    linarith

end
end ViramelisIV
#print axioms ViramelisIV.logit_strictMono_unit
#print axioms ViramelisIV.logit_growth_lower
#print axioms ViramelisIV.logit_growth_limit_one
#print axioms ViramelisIV.logit_decay_limit_zero
#print axioms ViramelisIV.adversarial_route_convergence
