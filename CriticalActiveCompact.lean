module
public import ActiveODEExistence
public import RotatingFull

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem critical_active_lower_compact (x m : ℝ→ℝ) (s a b l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c l=0)
    (hstart : x s=k ∧ m s=a)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hcm : Continuous m) :
    ∃ n δ, l<n ∧ n<b ∧ 0<δ ∧ (∀ t≥s,a≤m t ∧ m t≤n ∧ δ≤X (x t)) ∧
      ∀ t≥s,activeEnergy b l k η (x t) (m t)=stripPotential b l η a-stripPotential b l η l := by
  have hl' : 0<l ∧ l<b := ⟨lt_trans ha.1 ha.2,hl⟩
  have hmb : ∀ t≥s,m t<b := by
    intro t ht
    have hne := (critical_active_center_sides x m s b η k hη ⟨hk.1.le,hk.2.le⟩ hd hstate hmd).2 t ht
      (by rw [hstart.2]; linarith)
    by_contra hn
    push Not at hn
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht hcm.continuousOn (show b∈Icc (m s) (m t) from ⟨by rw [hstart.2]; linarith,hn⟩)
    exact (critical_active_center_sides x m s b η k hη ⟨hk.1.le,hk.2.le⟩ hd hstate hmd).2 u hu.1
      (by rw [hstart.2]; linarith) hu'
  have henergy : ∀ t≥s,activeEnergy b l k η (x t) (m t)=stripPotential b l η a-stripPotential b l η l := by
    intro t ht
    rcases eq_or_lt_of_le ht with he|he
    · rw [←he,hstart.1,hstart.2,activeEnergy,entropy_self_zero,zero_add]
    · have h := active_critical_energy_constant x m s t b H c k η l hb hη hd hf he
        (fun u hu=>⟨(hstate u hu.1).1,(hstate u hu.1).2,(hmb u hu.1).ne⟩)
        (fun u hu=>hxd u hu.1) (fun u hu=>hmd u hu.1)
      simpa only [hstart.1,hstart.2,activeEnergy,entropy_self_zero,zero_add] using h
  have hlevel : stripPotential b l η l<stripPotential b l η a :=
    strip_potential_strict_min b H c η a l hb hη ⟨ha.1,by linarith⟩ ⟨hl'.1,by linarith⟩ (Or.inr ⟨by linarith,hl⟩) ha.2.ne
  obtain ⟨n,hn,_⟩ := lower_potential_right_level b l η (stripPotential b l η a) hb hl' hη hlevel
  obtain ⟨δ,hδ,hδB⟩ := entropy_sublevel_interior k (stripPotential b l η a-stripPotential b l η l) hk
  refine ⟨n,δ,hn.1.1,hn.1.2,hδ,?_,henergy⟩
  intro t ht
  have hx := (hstate t ht).1
  have hm := (hstate t ht).2
  have hmb' := hmb t ht
  have he := henergy t ht
  unfold activeEnergy at he
  have hen := entropy_nonnegative k (x t) ⟨hk.1.le,hk.2.le⟩ hx
  have hpot : stripPotential b l η (m t)≤stripPotential b l η a := by linarith
  have hlo : a≤m t := by
    by_contra hn
    push Not at hn
    have hh := strip_potential_strict_anti_lower b l η hb hη hl'
      ⟨hm.1,lt_trans hn ha.2⟩ ha hn
    linarith
  have hhi : m t≤n := by
    by_contra hn'
    push Not at hn'
    have hh := strip_potential_strict_mono_lower_inward b l η hb hη hl' hn.1
      ⟨lt_trans hn.1.1 hn',hmb'⟩ hn'
    linarith [hn.2]
  have hmin : stripPotential b l η l≤stripPotential b l η (m t) := by
    rcases eq_or_ne (m t) l with he|he
    · rw [he]
    · exact (strip_potential_strict_min b H c η (m t) l hb hη hm ⟨hl'.1,by linarith⟩ (Or.inr ⟨hmb',hl⟩) he).le
  exact ⟨hlo,hhi,hδB (x t) hx (by linarith)⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_active_lower_compact
