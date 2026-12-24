module
public import CriticalMonotone

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem strip_potential_diverges_center (b r η : ℝ)
    (hb : 0<b ∧ b<1) (hr : r≠b) (hη : 0<η) :
    Tendsto (stripPotential b r η) (𝓝[≠] b) atTop := by
  have hc : potentialC b r<0 := by
    unfold potentialC
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr hr))) (mul_pos hb.1 (sub_pos.mpr hb.2))
  have hd : Tendsto (fun m:ℝ=>m-b) (𝓝[≠] b) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous fun m:ℝ=>m-b := continuous_id.sub continuous_const
      have hh : Tendsto (fun m:ℝ=>m-b) (𝓝 b) (𝓝 (b-b)) := hcont.continuousAt.tendsto
      simpa using hh.mono_left (nhdsWithin_le_nhds : 𝓝[≠] b ≤ 𝓝 b)
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact sub_ne_zero.mpr hm
  have hlog := Real.tendsto_log_nhdsNE_zero.comp hd
  have hlog' : Tendsto (fun m:ℝ=>Real.log (m-b)) (𝓝[≠] b) atBot := hlog
  have hp := hlog'.const_mul_atBot_of_neg hc
  have h1 : Tendsto (fun m=>potentialA b r * Real.log m) (𝓝[≠] b)
      (𝓝 (potentialA b r*Real.log b)) :=
    ((Real.continuousAt_log hb.1.ne').tendsto.mono_left nhdsWithin_le_nhds).const_mul _
  have h2 : Tendsto (fun m:ℝ=>1-m) (𝓝[≠] b) (𝓝 (1-b)) :=
    (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h3 := ((Real.continuousAt_log (sub_ne_zero.mpr hb.2.ne')).tendsto.comp h2).const_mul (potentialB b r)
  have h3' : Tendsto (fun m=>potentialB b r*Real.log (1-m)) (𝓝[≠] b) (𝓝 (potentialB b r*Real.log (1-b))) := h3
  exact ((h1.sub h3').add_atTop hp).atTop_div_const (by positivity)

theorem perfect_critical_energy_constant (x m : ℝ → ℝ) (s η c r : ℝ)
    (hη : 0<η) (hr : r*(1-r)/2-c=0)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t)
    (hne : m s≠1/2) (t : ℝ) (ht : s≤t) :
    activeEnergy (1/2) r 1 η (x t) (m t) = activeEnergy (1/2) r 1 η (x s) (m s) := by
  rcases ht.eq_or_lt with he|hl
  · simp [he]
  have hder : ∀ z≥s, HasDerivAt (fun v=>activeEnergy (1/2) r 1 η (x v) (m v)) 0 z := by
    intro z hz
    have hh := hstate z hz
    have hne' := perfect_critical_never_hits_center x m s η hη hstate hmd hne z hz
    have hx : HasDerivAt x (X (x z)*activeF (1/2) (1/8) c (m z)) z := by
      convert hxd z hz using 1
      unfold perfectXVel activeF
      ring
    have hf : activeF (1/2) (1/8) c r=0 := by unfold activeF; nlinarith
    exact active_energy_critical_derivative x m z (1/2) (1/8) c 1 η r (by norm_num) hη hh.1 hh.2 hne' (by norm_num) hf hx (hmd z hz)
  exact derivative_zero_endpoint_eq _ s t hl
    (fun z hz=>(hder z hz.1).continuousAt.continuousWithinAt)
    (fun z hz=>hder z hz.1.le)

theorem perfect_critical_limit_not_center (x m : ℝ → ℝ) (s η c r : ℝ)
    (hη : 0<η) (hr : r*(1-r)/2-c=0) (hrne : r≠1/2)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t)
    (hne : m s≠1/2) : ¬Tendsto m atTop (𝓝 (1/2)) := by
  intro hl
  have hwithin : Tendsto m atTop (𝓝[≠] (1/2)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hl,?_⟩
    filter_upwards [eventually_ge_atTop s] with t ht
    exact perfect_critical_never_hits_center x m s η hη hstate hmd hne t ht
  have hdiv := (strip_potential_diverges_center (1/2) r η (by norm_num) hrne hη).comp hwithin
  let C := activeEnergy (1/2) r 1 η (x s) (m s)+stripPotential (1/2) r η r
  have hlarge := tendsto_atTop.mp hdiv (C+1)
  have he := (hlarge.and (eventually_ge_atTop s)).exists
  obtain ⟨t,ht,hts⟩ := he
  have henergy := perfect_critical_energy_constant x m s η c r hη hr hstate hxd hmd hne t hts
  have hnon := entropy_nonnegative 1 (x t) (by norm_num) (hstate t hts).1
  unfold activeEnergy at henergy
  change C+1≤stripPotential (1/2) r η (m t) at ht
  dsimp [C] at ht
  unfold activeEnergy at ht
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.strip_potential_diverges_center
#print axioms ViramelisIV.perfect_critical_energy_constant
#print axioms ViramelisIV.perfect_critical_limit_not_center
