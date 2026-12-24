module
public import PerfectRegimes

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def perfectK1 (c : ℝ) : ℝ := 1/(2*rootU 1 c)
def perfectK2 (c : ℝ) : ℝ := 1/(2*rootL 1 c)

theorem perfect_threshold_order (c : ℝ) (hc : 0<c ∧ c<1/8) :
    1/2<perfectK1 c ∧ perfectK1 c<1 ∧ 1<perfectK2 c := by
  obtain ⟨hl,hu,_,_⟩ := perfect_root_zero_and_order c hc
  unfold perfectK1 perfectK2
  have hu2 : 0<2*rootU 1 c := by linarith [hu.1]
  have hl2 : 0<2*rootL 1 c := by linarith [hl.1]
  exact ⟨(lt_div_iff₀ hu2).mpr (by linarith [hu.2]),(div_lt_iff₀ hu2).mpr (by linarith [hu.1]),
    (lt_div_iff₀ hl2).mpr (by linarith [hl.2])⟩

theorem perfect_extinct_low_cost_range (x m : ℝ→ℝ) (s η k c : ℝ)
    (hη : 0<η) (hc : 0<c ∧ c<1/8) (hk : 1/2<k ∧ k≤perfectK1 c)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k))) := by
  obtain ⟨hl,hu,hfl,hfu⟩ := perfect_root_zero_and_order c hc
  have hh := perfect_threshold_order c hc
  have hk1 : k<1 := lt_of_le_of_lt hk.2 hh.2.1
  let r : ℝ := 1/(2*k)
  have hk2 : 0<2*k := by linarith [hk.1]
  have hu2 : 0<2*rootU 1 c := by linarith [hu.1]
  have hru : rootU 1 c≤r := by
    have hh := (le_div_iff₀ hu2).mp hk.2
    exact (le_div_iff₀ hk2).mpr (by nlinarith)
  have hfr : r*(1-r)/2-c≤0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hru) (show 0≤r+rootU 1 c-1 by linarith [hu.1])]
  exact perfect_extinct_equilibrium_limit x m s η k c hη hk.1 hk1.ne hfr hstate hxd hmd

theorem perfect_extinct_high_cost_range (x m : ℝ→ℝ) (s η k c : ℝ)
    (hη : 0<η) (hc : 0<c ∧ c<1/8) (hk : perfectK2 c≤k)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k))) := by
  obtain ⟨hl,hu,hfl,hfu⟩ := perfect_root_zero_and_order c hc
  have hh := perfect_threshold_order c hc
  have hk1 : 1<k := lt_of_lt_of_le hh.2.2 hk
  let r : ℝ := 1/(2*k)
  have hk2 : 0<2*k := by linarith
  have hl2 : 0<2*rootL 1 c := by linarith [hl.1]
  have hrl : r≤rootL 1 c := by
    have hh := (div_le_iff₀ hl2).mp hk
    exact (div_le_iff₀ hk2).mpr (by nlinarith)
  have hfr : r*(1-r)/2-c≤0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrl) (show 0≤1-r-rootL 1 c by linarith [hl.2])]
  exact perfect_extinct_equilibrium_limit x m s η k c hη (by linarith) hk1.ne' hfr hstate hxd hmd

theorem perfect_upper_cost_range (x m : ℝ→ℝ) (s η k c : ℝ)
    (hη : 0<η) (hc : 0<c ∧ c<1/8) (hk : perfectK1 c<k ∧ k<1)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 (nullcline (1/2) k (rootU 1 c))) ∧ Tendsto m atTop (𝓝 (rootU 1 c)) := by
  obtain ⟨hl,hu,hfl,hfu⟩ := perfect_root_zero_and_order c hc
  exact perfect_upper_equilibrium_limit x m s η k c (rootU 1 c) hη hu hk hfu hstate hxd hmd

theorem perfect_lower_cost_range (x m : ℝ→ℝ) (s η k c : ℝ)
    (hη : 0<η) (hc : 0<c ∧ c<1/8) (hk : 1<k ∧ k<perfectK2 c)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 (nullcline (1/2) k (rootL 1 c))) ∧ Tendsto m atTop (𝓝 (rootL 1 c)) := by
  obtain ⟨hl,hu,hfl,hfu⟩ := perfect_root_zero_and_order c hc
  exact perfect_lower_equilibrium_limit x m s η k c (rootL 1 c) hη hl hk hfl hstate hxd hmd

end
end ViramelisIV
#print axioms ViramelisIV.perfect_threshold_order
#print axioms ViramelisIV.perfect_extinct_low_cost_range
#print axioms ViramelisIV.perfect_extinct_high_cost_range
#print axioms ViramelisIV.perfect_upper_cost_range
#print axioms ViramelisIV.perfect_lower_cost_range
