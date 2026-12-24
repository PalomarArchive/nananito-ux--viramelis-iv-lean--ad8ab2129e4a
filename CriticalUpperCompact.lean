module
public import CriticalActiveReturn

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem critical_active_upper_compact (x m : ℝ→ℝ) (s z b r H c k η : ℝ)
    (hb : 0<b ∧ b<1) (hr : b<r ∧ r<z ∧ z<1)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0)
    (hstart : x s=k ∧ m s=z)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hcm : Continuous m) :
    ∃ n δ,b<n ∧ n<r ∧ 0<δ ∧ (∀ t≥s,n≤m t ∧ m t≤z ∧ δ≤X (x t)) ∧
      ∀ t≥s,activeEnergy b r k η (x t) (m t)=stripPotential b r η z-stripPotential b r η r := by
  have hr' : b<r ∧ r<1 := ⟨hr.1,lt_trans hr.2.1 hr.2.2⟩
  have hmb : ∀ t≥s,b<m t := by
    intro t ht
    by_contra hn
    push Not at hn
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' ht hcm.continuousOn (show b∈Icc (m t) (m s) from ⟨hn,by rw [hstart.2]; linarith [hr.1,hr.2.1]⟩)
    exact (critical_active_center_sides x m s b η k hη ⟨hk.1.le,hk.2.le⟩ hd hstate hmd).2 u hu.1
      (by rw [hstart.2]; linarith [hr.1,hr.2.1]) hu'
  have henergy : ∀ t≥s,activeEnergy b r k η (x t) (m t)=stripPotential b r η z-stripPotential b r η r := by
    intro t ht
    rcases eq_or_lt_of_le ht with he|he
    · rw [←he,hstart.1,hstart.2,activeEnergy,entropy_self_zero,zero_add]
    · have h := active_critical_energy_constant x m s t b H c k η r hb hη hd hf he
        (fun u hu=>⟨(hstate u hu.1).1,(hstate u hu.1).2,(hmb u hu.1).ne'⟩)
        (fun u hu=>hxd u hu.1) (fun u hu=>hmd u hu.1)
      simpa only [hstart.1,hstart.2,activeEnergy,entropy_self_zero,zero_add] using h
  have hlevel : stripPotential b r η r<stripPotential b r η z :=
    strip_potential_strict_min b H c η z r hb hη ⟨by linarith [hb.1,hr.1,hr.2.1],hr.2.2⟩ ⟨by linarith [hb.1,hr.1],hr'.2⟩ (Or.inl ⟨lt_trans hr.1 hr.2.1,hr.1⟩) hr.2.1.ne'
  obtain ⟨n,hn,_⟩ := upper_potential_left_level b r η (stripPotential b r η z) hb hr' hη hlevel
  obtain ⟨δ,hδ,hδB⟩ := entropy_sublevel_interior k (stripPotential b r η z-stripPotential b r η r) hk
  refine ⟨n,δ,hn.1.1,hn.1.2,hδ,?_,henergy⟩
  intro t ht
  have hx := (hstate t ht).1
  have hm := (hstate t ht).2
  have hmb' := hmb t ht
  have he := henergy t ht
  unfold activeEnergy at he
  have hen := entropy_nonnegative k (x t) ⟨hk.1.le,hk.2.le⟩ hx
  have hpot : stripPotential b r η (m t)≤stripPotential b r η z := by linarith
  have hlo : n≤m t := by
    by_contra hn'
    push Not at hn'
    have hh := strip_potential_strict_anti_upper_inward b r η hb hη hr'
      ⟨hmb',lt_trans hn' hn.1.2⟩ hn.1 hn'
    linarith [hn.2]
  have hhi : m t≤z := by
    by_contra hn'
    push Not at hn'
    have hh := strip_potential_strict_mono_right_of_root b r η hb hη hr'
      ⟨hr.2.1,hr.2.2⟩ ⟨lt_trans hr.2.1 hn',hm.2⟩ hn'
    linarith
  have hmin : stripPotential b r η r≤stripPotential b r η (m t) := by
    rcases eq_or_ne (m t) r with he|he
    · rw [he]
    · exact (strip_potential_strict_min b H c η (m t) r hb hη hm ⟨by linarith [hr.1,hb.1],hr'.2⟩ (Or.inl ⟨hmb',hr.1⟩) he).le
  exact ⟨hlo,hhi,hδB (x t) hx (by linarith)⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_active_upper_compact