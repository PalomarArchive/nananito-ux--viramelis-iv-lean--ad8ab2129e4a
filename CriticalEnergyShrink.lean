module
public import CriticalUpperReturn
public import CriticalActiveCompact
public import CriticalIdentification
public import EntropyBranches

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem strict_well_sublevel_shrinks (f:ℝ→ℝ) (l p u ε:ℝ)
    (hl:l<p) (hu:p<u) (hε:0<ε)
    (hmin:∀ x∈Ioo l u,x≠p → f p<f x)
    (ha:StrictAntiOn f (Ioo l p)) (hm:StrictMonoOn f (Ioo p u)) :
    ∃ δ>0,∀ x∈Ioo l u,f x-f p<δ → |x-p|<ε := by
  let d:=min (ε/2) (min ((p-l)/2) ((u-p)/2))
  have hd:0<d:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hde:d<ε := by unfold d; linarith [min_le_left (ε/2) (min ((p-l)/2) ((u-p)/2))]
  have hdl:d<p-l := by unfold d; linarith [min_le_right (ε/2) (min ((p-l)/2) ((u-p)/2)),min_le_left ((p-l)/2) ((u-p)/2)]
  have hdu:d<u-p := by unfold d; linarith [min_le_right (ε/2) (min ((p-l)/2) ((u-p)/2)),min_le_right ((p-l)/2) ((u-p)/2)]
  have hleft:l<p-d ∧ p-d<p := ⟨by linarith,by linarith⟩
  have hright:p<p+d ∧ p+d<u := ⟨by linarith,by linarith⟩
  have hFleft:f p<f (p-d) := hmin _ ⟨hleft.1,by linarith⟩ (by linarith)
  have hFright:f p<f (p+d) := hmin _ ⟨by linarith,hright.2⟩ (by linarith)
  let δ:=min (f (p-d)-f p) (f (p+d)-f p)
  refine ⟨δ,lt_min (sub_pos.mpr hFleft) (sub_pos.mpr hFright),?_⟩
  intro x hx hfx
  have hxlo:p-d<x := by
    by_contra hn
    push Not at hn
    have hh:f (p-d)≤f x := ha.antitoneOn ⟨hx.1,by linarith⟩ hleft hn
    unfold δ at hfx
    linarith [min_le_left (f (p-d)-f p) (f (p+d)-f p)]
  have hxhi:x<p+d := by
    by_contra hn
    push Not at hn
    have hh:f (p+d)≤f x := hm.monotoneOn hright ⟨by linarith,hx.2⟩ hn
    unfold δ at hfx
    linarith [min_le_right (f (p-d)-f p) (f (p+d)-f p)]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem critical_energy_upper_shrinks (b r k η ε:ℝ)
    (hb:0<b ∧ b<1) (hr:b<r ∧ r<1) (hk:0<k ∧ k<1) (hη:0<η) (hε:0<ε) :
    ∃ δ>0,∀ x∈Ioo (0:ℝ) 1,∀ m∈Ioo b 1,activeEnergy b r k η x m<δ →
      |x-k|<ε ∧ |m-r|<ε := by
  obtain ⟨d₁,hd₁,h₁⟩:=strict_well_sublevel_shrinks (binaryEntropyGap k) 0 k 1 ε hk.1 hk.2 hε
    (fun x hx hne=>entropy_strict_min k x hk hx hne) (entropy_left_strict_anti k hk) (entropy_right_strict_mono k hk)
  obtain ⟨d₂,hd₂,h₂⟩:=strict_well_sublevel_shrinks (stripPotential b r η) b r 1 ε hr.1 hr.2 hε
    (fun m hm hne=>strip_potential_strict_min b 0 0 η m r hb hη ⟨lt_trans hb.1 hm.1,hm.2⟩
      ⟨lt_trans hb.1 hr.1,hr.2⟩ (Or.inl ⟨hm.1,hr.1⟩) hne)
    (strip_potential_strict_anti_upper_inward b r η hb hη hr)
    (strip_potential_strict_mono_right_of_root b r η hb hη hr)
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,?_⟩
  intro x hx m hm he
  have hX:0≤binaryEntropyGap k x := by
    rcases eq_or_ne x k with h|h
    · simp [h,entropy_self_zero]
    · have hh:=entropy_strict_min k x hk hx h
      rw [entropy_self_zero] at hh
      exact hh.le
  have hM:stripPotential b r η r≤stripPotential b r η m := by
    rcases eq_or_ne m r with h|h
    · rw [h]
    · exact (strip_potential_strict_min b 0 0 η m r hb hη ⟨lt_trans hb.1 hm.1,hm.2⟩
        ⟨lt_trans hb.1 hr.1,hr.2⟩ (Or.inl ⟨hm.1,hr.1⟩) h).le
  unfold activeEnergy at he
  exact ⟨h₁ x hx (by rw [entropy_self_zero]; linarith [min_le_left d₁ d₂]),
    h₂ m hm (by linarith [min_le_right d₁ d₂])⟩

theorem critical_energy_lower_shrinks (b r k η ε:ℝ)
    (hb:0<b ∧ b<1) (hr:0<r ∧ r<b) (hk:0<k ∧ k<1) (hη:0<η) (hε:0<ε) :
    ∃ δ>0,∀ x∈Ioo (0:ℝ) 1,∀ m∈Ioo (0:ℝ) b,activeEnergy b r k η x m<δ →
      |x-k|<ε ∧ |m-r|<ε := by
  obtain ⟨d₁,hd₁,h₁⟩:=strict_well_sublevel_shrinks (binaryEntropyGap k) 0 k 1 ε hk.1 hk.2 hε
    (fun x hx hne=>entropy_strict_min k x hk hx hne) (entropy_left_strict_anti k hk) (entropy_right_strict_mono k hk)
  obtain ⟨d₂,hd₂,h₂⟩:=strict_well_sublevel_shrinks (stripPotential b r η) 0 r b ε hr.1 hr.2 hε
    (fun m hm hne=>strip_potential_strict_min b 0 0 η m r hb hη ⟨hm.1,lt_trans hm.2 hb.2⟩
      ⟨hr.1,lt_trans hr.2 hb.2⟩ (Or.inr ⟨hm.2,hr.2⟩) hne)
    (strip_potential_strict_anti_lower b r η hb hη hr)
    (strip_potential_strict_mono_lower_inward b r η hb hη hr)
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,?_⟩
  intro x hx m hm he
  have hX:0≤binaryEntropyGap k x := by
    rcases eq_or_ne x k with h|h
    · simp [h,entropy_self_zero]
    · have hh:=entropy_strict_min k x hk hx h
      rw [entropy_self_zero] at hh
      exact hh.le
  have hM:stripPotential b r η r≤stripPotential b r η m := by
    rcases eq_or_ne m r with h|h
    · rw [h]
    · exact (strip_potential_strict_min b 0 0 η m r hb hη ⟨hm.1,lt_trans hm.2 hb.2⟩
        ⟨hr.1,lt_trans hr.2 hb.2⟩ (Or.inr ⟨hm.2,hr.2⟩) h).le
  unfold activeEnergy at he
  exact ⟨h₁ x hx (by rw [entropy_self_zero]; linarith [min_le_left d₁ d₂]),
    h₂ m hm (by linarith [min_le_right d₁ d₂])⟩

end
end ViramelisIV
#print axioms ViramelisIV.strict_well_sublevel_shrinks
#print axioms ViramelisIV.critical_energy_upper_shrinks
#print axioms ViramelisIV.critical_energy_lower_shrinks
