module
public import ShootingEnergy

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem entropy_diverges_boundary_limit (x : ℝ→ℝ) (s p : ℝ)
    (hp : 0<p ∧ p<1) (hc : ContinuousOn x (Ici s))
    (hstate : ∀ t≥s,0<x t ∧ x t<1)
    (hE : Tendsto (fun t=>binaryEntropyGap p (x t)) atTop atTop) :
    Tendsto x atTop (𝓝 0) ∨ Tendsto x atTop (𝓝 1) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (tendsto_atTop.mp hE (1:ℝ))
  let S:=max s T
  have hs (t : ℝ) (ht : S≤t) : s≤t := le_trans (le_max_left _ _) ht
  have hne (t : ℝ) (ht : S≤t) : x t≠p := by
    intro he
    have hh := hT t (le_trans (le_max_right _ _) ht)
    change 1≤binaryEntropyGap p (x t) at hh
    rw [he,entropy_self_zero] at hh
    norm_num at hh
  have hSide (t : ℝ) (ht : S≤t) :
    (x S<p → x t<p) ∧ (p<x S → p<x t) := by
    have hc' : ContinuousOn x (Icc S t) := hc.mono (fun z hz=>hs z hz.1)
    constructor
    · intro h
      by_contra hn
      push Not at hn
      obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht hc' (show p∈Icc (x S) (x t) from ⟨h.le,hn⟩)
      exact hne u hu.1 hu'
    · intro h
      by_contra hn
      push Not at hn
      obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' ht hc' (show p∈Icc (x t) (x S) from ⟨hn,h.le⟩)
      exact hne u hu.1 hu'
  rcases lt_or_gt_of_ne (hne _ le_rfl) with hleft|hright
  · left
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [eventually_ge_atTop S] with t ht
      exact lt_trans ha (hstate t (hs t ht)).1
    · intro a ha
      by_cases hap : p≤a
      · filter_upwards [eventually_ge_atTop S] with t ht
        exact lt_of_lt_of_le ((hSide t ht).1 hleft) hap
      · have hap' : a<p := lt_of_not_ge hap
        filter_upwards [eventually_ge_atTop S,tendsto_atTop.mp hE (binaryEntropyGap p a+1)] with t ht hEt
        by_contra hn
        push Not at hn
        have h := (entropy_left_strict_anti p hp).antitoneOn
          (show a∈Ioo 0 p from ⟨ha,hap'⟩)
          (show x t∈Ioo 0 p from ⟨(hstate t (hs t ht)).1,(hSide t ht).1 hleft⟩) hn
        change binaryEntropyGap p a+1≤binaryEntropyGap p (x t) at hEt
        linarith
  · right
    apply tendsto_order.mpr
    constructor
    · intro a ha
      by_cases hap : a≤p
      · filter_upwards [eventually_ge_atTop S] with t ht
        exact lt_of_le_of_lt hap ((hSide t ht).2 hright)
      · have hap' : p<a := lt_of_not_ge hap
        filter_upwards [eventually_ge_atTop S,tendsto_atTop.mp hE (binaryEntropyGap p a+1)] with t ht hEt
        by_contra hn
        push Not at hn
        have h := (entropy_right_strict_mono p hp).monotoneOn
          (show x t∈Ioo p 1 from ⟨(hSide t ht).2 hright,(hstate t (hs t ht)).2⟩)
          (show a∈Ioo p 1 from ⟨hap',ha⟩) hn
        change binaryEntropyGap p a+1≤binaryEntropyGap p (x t) at hEt
        linarith
    · intro a ha
      filter_upwards [eventually_ge_atTop S] with t ht
      exact lt_trans (hstate t (hs t ht)).2 ha

theorem shooting_potential_upper_bound (b l η a n : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (ha : 0<a) (hn : n<b) :
    ∃ C : ℝ,∀ m∈Icc a n,stripPotential b l η m≤C := by
  have hc : ContinuousOn (stripPotential b l η) (Icc a n) := by
    intro m hm
    have hh : 0<m ∧ m<b := ⟨lt_of_lt_of_le ha hm.1,lt_of_le_of_lt hm.2 hn⟩
    exact (strip_potential_deriv b 0 0 η m l hb hη.ne' ⟨hh.1,lt_trans hh.2 hb.2⟩ hh.2.ne).continuousAt.continuousWithinAt
  have hcompact := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨C,hC⟩ := hcompact.bddAbove
  exact ⟨C,fun m hm=>hC ⟨m,hm,rfl⟩⟩

theorem shooting_confined_entropy_diverges (x m : ℝ→ℝ) (s b l p η a n : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (ha : 0<a) (hn : n<b)
    (hm : ∀ t≥s,m t∈Icc a n)
    (hV : Tendsto (fun t=>activeEnergy b l p η (x t) (m t)) atTop atTop) :
    Tendsto (fun t=>binaryEntropyGap p (x t)) atTop atTop := by
  obtain ⟨C,hC⟩ := shooting_potential_upper_bound b l η a n hb hη ha hn
  apply tendsto_atTop.mpr
  intro u
  filter_upwards [eventually_ge_atTop s,tendsto_atTop.mp hV (u+C-stripPotential b l η l)] with t ht hV'
  have hP := hC (m t) (hm t ht)
  change u+C-stripPotential b l η l≤activeEnergy b l p η (x t) (m t) at hV'
  unfold activeEnergy at hV'
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.entropy_diverges_boundary_limit
#print axioms ViramelisIV.shooting_potential_upper_bound
#print axioms ViramelisIV.shooting_confined_entropy_diverges
