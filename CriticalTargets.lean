module
public import CriticalIdentification

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def criticalInitialX (r η m target : ℝ) : ℝ :=
  Real.exp (stripPotential (1/2) r η m-stripPotential (1/2) r η target)

theorem critical_lower_initial_valid (r η m target : ℝ)
    (hη : 0<η) (hr : 0<r ∧ r<1/2) (hm : r<m ∧ m<target) (ht : target<1/2) :
    0<criticalInitialX r η m target ∧ criticalInitialX r η m target<1 := by
  have hh := strip_potential_strict_mono_lower_inward (1/2) r η (by norm_num) hη hr
    (show m∈Ioo r (1/2) from ⟨hm.1,lt_trans hm.2 ht⟩)
    (show target∈Ioo r (1/2) from ⟨lt_trans hm.1 hm.2,ht⟩) hm.2
  unfold criticalInitialX
  exact ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith⟩

theorem critical_upper_initial_valid (r η m target : ℝ)
    (hη : 0<η) (hr : 1/2<r ∧ r<1) (hm : target<m ∧ m<r) (ht : 1/2<target) :
    0<criticalInitialX r η m target ∧ criticalInitialX r η m target<1 := by
  have hh := strip_potential_strict_anti_upper_inward (1/2) r η (by norm_num) hη hr
    (show target∈Ioo (1/2) r from ⟨ht,lt_trans hm.1 hm.2⟩)
    (show m∈Ioo (1/2) r from ⟨lt_trans ht hm.1,hm.2⟩) hm.1
  unfold criticalInitialX
  exact ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith⟩

theorem critical_lower_target_from_initial (x m : ℝ → ℝ) (s η c target : ℝ)
    (hη : 0<η) (hc : 0<c ∧ c<1/8)
    (hstart : rootL 1 c<m s ∧ m s<target ∧ target<1/2)
    (hxstart : x s=criticalInitialX (rootL 1 c) η (m s) target)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t) :
    Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 target) := by
  obtain ⟨hL,hU,hLf,hUf⟩ := perfect_root_zero_and_order c hc
  obtain ⟨l,hl,hu,hx,hm⟩ := perfect_critical_all_interior_limits x m s η c hη hc hstate hxd hmd
  have hs : m s<1/2 := lt_trans hstart.2.1 hstart.2.2
  have hle : l≤1/2 := le_of_tendsto hm (by
    filter_upwards [eventually_ge_atTop s] with t ht
    exact ((perfect_critical_side x m s η t hη hstate hmd ht).1 hs).le)
  have hlne : l≠1/2 := by
    intro he
    apply perfect_critical_limit_not_center x m s η c (rootL 1 c) hη hLf hL.2.ne hstate hxd hmd hs.ne
    simpa [he] using hm
  have hW := perfect_critical_energy_identifies_limit x m s η c (rootL 1 c) l hη hLf
    ⟨lt_trans hL.1 hl,lt_trans hu hU.2⟩ hlne hstate hxd hmd hs.ne hx hm
  rw [hxstart,criticalInitialX,Real.log_exp] at hW
  have hh : stripPotential (1/2) (rootL 1 c) η l=stripPotential (1/2) (rootL 1 c) η target := by linarith
  have hmono := strip_potential_strict_mono_lower_inward (1/2) (rootL 1 c) η (by norm_num) hη hL
  have he := hmono.injOn (show l∈Ioo (rootL 1 c) (1/2) from ⟨hl,lt_of_le_of_ne hle hlne⟩)
    (show target∈Ioo (rootL 1 c) (1/2) from ⟨lt_trans hstart.1 hstart.2.1,hstart.2.2⟩) hh
  exact ⟨hx,by simpa [he] using hm⟩

theorem critical_upper_target_from_initial (x m : ℝ → ℝ) (s η c target : ℝ)
    (hη : 0<η) (hc : 0<c ∧ c<1/8)
    (hstart : 1/2<target ∧ target<m s ∧ m s<rootU 1 c)
    (hxstart : x s=criticalInitialX (rootU 1 c) η (m s) target)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t) :
    Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 target) := by
  obtain ⟨hL,hU,hLf,hUf⟩ := perfect_root_zero_and_order c hc
  obtain ⟨l,hl,hu,hx,hm⟩ := perfect_critical_all_interior_limits x m s η c hη hc hstate hxd hmd
  have hs : 1/2<m s := lt_trans hstart.1 hstart.2.1
  have hle : 1/2≤l := ge_of_tendsto hm (by
    filter_upwards [eventually_ge_atTop s] with t ht
    exact ((perfect_critical_side x m s η t hη hstate hmd ht).2.1 hs).le)
  have hlne : l≠1/2 := by
    intro he
    apply perfect_critical_limit_not_center x m s η c (rootU 1 c) hη hUf hU.1.ne' hstate hxd hmd hs.ne'
    simpa [he] using hm
  have hW := perfect_critical_energy_identifies_limit x m s η c (rootU 1 c) l hη hUf
    ⟨lt_trans hL.1 hl,lt_trans hu hU.2⟩ hlne hstate hxd hmd hs.ne' hx hm
  rw [hxstart,criticalInitialX,Real.log_exp] at hW
  have hh : stripPotential (1/2) (rootU 1 c) η l=stripPotential (1/2) (rootU 1 c) η target := by linarith
  have hmono := strip_potential_strict_anti_upper_inward (1/2) (rootU 1 c) η (by norm_num) hη hU
  have he := hmono.injOn (show l∈Ioo (1/2) (rootU 1 c) from ⟨lt_of_le_of_ne hle hlne.symm,hu⟩)
    (show target∈Ioo (1/2) (rootU 1 c) from ⟨hstart.1,lt_trans hstart.2.1 hstart.2.2⟩) hh
  exact ⟨hx,by simpa [he] using hm⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_lower_initial_valid
#print axioms ViramelisIV.critical_upper_initial_valid
#print axioms ViramelisIV.critical_lower_target_from_initial
#print axioms ViramelisIV.critical_upper_target_from_initial
