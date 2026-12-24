module
public import CoordinationLimits

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem coordXVel_bound (γ c : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x y : ℝ,0≤x → x≤1 → 0≤y → y≤1 → |coordXVel γ c x y|≤C := by
  apply compact_square_bound
  unfold coordXVel X
  fun_prop

theorem symmetric_coordination_on_boundary (x y : ℝ→ℝ) (s γ : ℝ)
    (hg : 0<γ) (hs : x s+y s=1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s, HasDerivAt x (coordXVel γ (γ/2) (x t) (y t)) t)
    (hyd : ∀ t≥s, HasDerivAt y (coordXVel γ (γ/2) (y t) (x t)) t) :
    Tendsto x atTop (𝓝 (1/2)) ∧ Tendsto y atTop (𝓝 (1/2)) := by
  have he : ∀ t≥s,x t+y t=1 := fun t ht=>(symmetric_sum_sign_preserved x y s γ hg hstate hxd hyd t ht).2.2 hs
  obtain ⟨C,hC,hCb⟩ := coordXVel_bound γ (γ/2)
  have hV : ∀ t≥s,HasDerivAt (fun z=>binaryEntropyGap (1/2) (x z)) (-γ*(x t-1/2)^2) t := by
    intro t ht
    convert entropy_derivative_along x t (1/2) (γ*y t-γ/2) (hstate t ht).1 (hxd t ht) using 1
    have hh : y t=1-x t := by linarith [he t ht]
    rw [hh]
    ring
  have hx := lyapunov_quadratic_convergence x (fun z=>binaryEntropyGap (1/2) (x z))
    (fun z=>coordXVel γ (γ/2) (x z) (y z)) (fun z=> -γ*(x z-1/2)^2)
    s (1/2) γ C 0 hg hC hxd hV
    (fun t ht=>hCb _ _ (hstate t ht).1.1.le (hstate t ht).1.2.le (hstate t ht).2.1.le (hstate t ht).2.2.le)
    (fun t ht=>entropy_nonnegative (1/2) (x t) (by norm_num) (hstate t ht).1) (fun _ _=>le_rfl)
  refine ⟨hx,?_⟩
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1:ℝ)) atTop (𝓝 1)).sub hx
  have hh' : Tendsto (fun t=>1-x t) atTop (𝓝 (1/2)) := by convert hh using 1; norm_num
  apply hh'.congr'
  filter_upwards [eventually_ge_atTop s] with t ht
  linarith [he t ht]

theorem symmetric_coordination_exact_limit (x y : ℝ→ℝ) (s γ : ℝ)
    (hg : 0<γ)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s, HasDerivAt x (coordXVel γ (γ/2) (x t) (y t)) t)
    (hyd : ∀ t≥s, HasDerivAt y (coordXVel γ (γ/2) (y t) (x t)) t) :
    (1<x s+y s → Tendsto x atTop (𝓝 1) ∧ Tendsto y atTop (𝓝 1)) ∧
    (x s+y s<1 → Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0)) ∧
    (x s+y s=1 → Tendsto x atTop (𝓝 (1/2)) ∧ Tendsto y atTop (𝓝 (1/2))) :=
  ⟨fun hs=>symmetric_coordination_above x y s γ hg hs hstate hxd hyd,
   fun hs=>symmetric_coordination_below x y s γ hg hs hstate hxd hyd,
   fun hs=>symmetric_coordination_on_boundary x y s γ hg hs hstate hxd hyd⟩

theorem adversarial_route_enters_fixation_region (x y : ℝ→ℝ) (s γ cx cy h : ℝ)
    (hg : 0<γ) (hc : cx<h) (hcy : cy<γ)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (X (x t)*(γ*y t+h-cx)) t)
    (hyd : ∀ t≥s,HasDerivAt y (X (y t)*(γ*x t-cy)) t) :
    ∃ T≥s,∀ t≥T,1<x t+y t := by
  have hh:=adversarial_route_convergence x y s γ cx cy h hg hc hcy hstate hxd hyd
  have ht := (tendsto_order.mp (hh.1.add hh.2)).1 (1:ℝ) (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ht
  exact ⟨max s T,le_max_left _ _,fun t ht=>hT t (le_trans (le_max_right _ _) ht)⟩

theorem symmetric_pulse_switch_suffices (x y : ℝ→ℝ) (T γ : ℝ)
    (hg : 0<γ) (hs : 1<x T+y T)
    (hstate : ∀ t≥T,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥T, HasDerivAt x (coordXVel γ (γ/2) (x t) (y t)) t)
    (hyd : ∀ t≥T, HasDerivAt y (coordXVel γ (γ/2) (y t) (x t)) t) :
    Tendsto x atTop (𝓝 1) ∧ Tendsto y atTop (𝓝 1) :=
  symmetric_coordination_above x y T γ hg hs hstate hxd hyd

end
end ViramelisIV
#print axioms ViramelisIV.coordXVel_bound
#print axioms ViramelisIV.symmetric_coordination_on_boundary
#print axioms ViramelisIV.symmetric_coordination_exact_limit
#print axioms ViramelisIV.adversarial_route_enters_fixation_region
#print axioms ViramelisIV.symmetric_pulse_switch_suffices
