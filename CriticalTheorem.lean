module
public import CriticalLimits

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem perfect_critical_all_interior_limits (x m : ℝ → ℝ) (s η c : ℝ)
    (hη : 0<η) (hc : 0<c ∧ c<1/8)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t) :
    ∃ r, rootL 1 c<r ∧ r<rootU 1 c ∧ Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 r) := by
  obtain ⟨hL,hU,hLf,hUf⟩ := perfect_root_zero_and_order c hc
  by_cases hs : m s=1/2
  · have hh := perfect_critical_x_limit_at_center x m s η c hη hc.2 hs hstate hxd hmd
    exact ⟨1/2,hL.2,hU.1,hh.1,hh.2⟩
  · obtain ⟨r,hr0,hr1,hm,hlo,hhi⟩ := perfect_critical_m_limit x m s η hη hstate hmd
    have hrne : r≠1/2 := by
      intro he
      apply perfect_critical_limit_not_center x m s η c (rootL 1 c) hη hLf hL.2.ne hstate hxd hmd hs
      simpa [he] using hm
    have hx := perfect_critical_x_limit_off_center x m s η c r hη ⟨hr0,hr1⟩ hrne hstate hxd hmd hm
    have hmono := perfect_critical_m_monotone x m s η hη hstate hmd
    have hcase : ((∀ t≥s, m t≤r) ∧ r≤1/2) ∨ ((∀ t≥s, r≤m t) ∧ 1/2≤r) := by
      rcases lt_or_gt_of_ne hs with hh|hh
      · apply Or.inl
        refine ⟨?_,(hlo hh).2⟩
        intro t ht
        exact ge_of_tendsto hm (by
          filter_upwards [eventually_ge_atTop t] with z hz
          exact hmono.1 hh ht (le_trans ht hz) hz)
      · apply Or.inr
        refine ⟨?_,(hhi hh).1⟩
        intro t ht
        exact le_of_tendsto hm (by
          filter_upwards [eventually_ge_atTop t] with z hz
          exact hmono.2 hh ht (le_trans ht hz) hz)
    have hnotconst : ¬ (∀ t≥s,m t=r) := by
      intro hconst
      have hsame : m =ᶠ[𝓝 (s+1)] (fun _=>r) := by
        filter_upwards [Ioi_mem_nhds (show s<s+1 by linarith)] with z hz
        exact hconst z hz.le
      have hd0 : HasDerivAt m 0 (s+1) := (hasDerivAt_const (s+1) r).congr_of_eventuallyEq hsame
      have hz := (hmd (s+1) (by linarith)).unique hd0
      rw [perfect_critical_velocity,hconst (s+1) (by linarith)] at hz
      have hM : M r≠0 := by unfold M; exact mul_ne_zero hr0.ne' (sub_ne_zero.mpr hr1.ne')
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hη.ne') hM)
        (sub_ne_zero.mpr (hstate (s+1) (by linarith)).1.2.ne')) (sub_ne_zero.mpr hrne)) hz
    have hbounds : rootL 1 c<r ∧ r<rootU 1 c := by
      apply perfect_critical_limit_inside_roots x m s c r hc hstate hxd hx
      · exact hcase.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
      · intro hh
        rcases hcase with h|h
        · exact h.2
        · exact False.elim (hnotconst (fun t ht=>le_antisymm (hh t ht) (h.1 t ht)))
      · intro hh
        rcases hcase with h|h
        · exact False.elim (hnotconst (fun t ht=>le_antisymm (h.1 t ht) (hh t ht)))
        · exact h.2
    exact ⟨r,hbounds.1,hbounds.2,hx,hm⟩

end
end ViramelisIV
#print axioms ViramelisIV.perfect_critical_all_interior_limits
