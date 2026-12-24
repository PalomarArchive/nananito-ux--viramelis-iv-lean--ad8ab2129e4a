module
public import CriticalTheorem

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem perfect_critical_energy_identifies_limit (x m : ℝ → ℝ) (s η c r l : ℝ)
    (hη : 0<η) (hr : r*(1-r)/2-c=0) (hl : 0<l ∧ l<1) (hlne : l≠1/2)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t)
    (hne : m s≠1/2) (hx : Tendsto x atTop (𝓝 1)) (hm : Tendsto m atTop (𝓝 l)) :
    stripPotential (1/2) r η l = -Real.log (x s)+stripPotential (1/2) r η (m s) := by
  let V := fun t=> activeEnergy (1/2) r 1 η (x t) (m t)
  have heq : V =ᶠ[atTop] (fun _=> V s) := by
    filter_upwards [eventually_ge_atTop s] with t ht
    exact perfect_critical_energy_constant x m s η c r hη hr hstate hxd hmd hne t ht
  have ht1 : Tendsto V atTop (𝓝 (V s)) := tendsto_const_nhds.congr' heq.symm
  have hlog : Tendsto (fun t=>-Real.log (x t)) atTop (𝓝 (-Real.log 1)) :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp hx).neg
  have hW : Tendsto (fun t=>stripPotential (1/2) r η (m t)) atTop (𝓝 (stripPotential (1/2) r η l)) := by
    have hc : ContinuousAt (stripPotential (1/2) r η) l :=
      (strip_potential_deriv (1/2) (1/8) c η l r (by norm_num) hη.ne' hl hlne).continuousAt
    exact hc.tendsto.comp hm
  have ht2 : Tendsto V atTop (𝓝 (stripPotential (1/2) r η l-stripPotential (1/2) r η r)) := by
    have hh := (hlog.add hW).sub_const (stripPotential (1/2) r η r)
    simpa [V,activeEnergy,entropy_fixation] using hh
  have hh := tendsto_nhds_unique ht1 ht2
  unfold V activeEnergy at hh
  rw [entropy_fixation] at hh
  linarith

theorem strip_potential_strict_mono_right_of_root (b r η : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hr : b<r ∧ r<1) :
    StrictMonoOn (stripPotential b r η) (Ioo r 1) := by
  intro a ha z hz haz
  have hder : ∀ t∈Icc a z, HasDerivAt (stripPotential b r η) (-(activeF b 0 0 t-activeF b 0 0 r)/(η*M t*(t-b))) t := by
    intro t ht
    exact strip_potential_deriv b 0 0 η t r hb hη.ne'
      ⟨by linarith [hb.1,hr.1,ha.1,ht.1],by linarith [hz.2,ht.2]⟩ (by linarith [hr.1,ha.1,ht.1])
  apply derivative_positive_endpoint _ _ a z haz (fun t ht=>(hder t ht).continuousAt.continuousWithinAt)
    (fun t ht=>hder t ⟨ht.1.le,ht.2.le⟩)
  intro t ht
  exact (potential_slope_sign b 0 0 η t r hη
    ⟨by linarith [hb.1,hr.1,ha.1,ht.1],by linarith [hz.2,ht.2]⟩
    (Or.inl ⟨by linarith [hr.1,ha.1,ht.1],hr.1⟩)).2.mpr (by linarith [ha.1,ht.1])

theorem strip_potential_strict_mono_lower_inward (b r η : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hr : 0<r ∧ r<b) :
    StrictMonoOn (stripPotential b r η) (Ioo r b) := by
  intro a ha z hz haz
  have ha' : r<a ∧ a<b := ha
  have hz' : r<z ∧ z<b := hz
  have hder : ∀ t∈Icc a z, HasDerivAt (stripPotential b r η) (-(activeF b 0 0 t-activeF b 0 0 r)/(η*M t*(t-b))) t := by
    intro t ht
    exact strip_potential_deriv b 0 0 η t r hb hη.ne'
      ⟨by linarith [hr.1,ha'.1,ht.1],by linarith [hb.2,hz'.2,ht.2]⟩ (by linarith [hz'.2,ht.2])
  apply derivative_positive_endpoint _ _ a z haz (fun t ht=>(hder t ht).continuousAt.continuousWithinAt)
    (fun t ht=>hder t ⟨ht.1.le,ht.2.le⟩)
  intro t ht
  exact (potential_slope_sign b 0 0 η t r hη
    ⟨by linarith [hr.1,ha'.1,ht.1],by linarith [hb.2,hz'.2,ht.2]⟩
    (Or.inr ⟨by linarith [hz'.2,ht.2],hr.2⟩)).2.mpr (by linarith [ha'.1,ht.1])

theorem strip_potential_strict_anti_upper_inward (b r η : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hr : b<r ∧ r<1) :
    StrictAntiOn (stripPotential b r η) (Ioo b r) := by
  intro a ha z hz haz
  have ha' : b<a ∧ a<r := ha
  have hz' : b<z ∧ z<r := hz
  have hder : ∀ t∈Icc a z, HasDerivAt (stripPotential b r η) (-(activeF b 0 0 t-activeF b 0 0 r)/(η*M t*(t-b))) t := by
    intro t ht
    exact strip_potential_deriv b 0 0 η t r hb hη.ne'
      ⟨by linarith [hb.1,ha'.1,ht.1],by linarith [hr.2,hz'.2,ht.2]⟩ (by linarith [ha'.1,ht.1])
  apply derivative_negative_endpoint _ _ a z haz (fun t ht=>(hder t ht).continuousAt.continuousWithinAt)
    (fun t ht=>hder t ⟨ht.1.le,ht.2.le⟩)
  intro t ht
  exact (potential_slope_sign b 0 0 η t r hη
    ⟨by linarith [hb.1,ha'.1,ht.1],by linarith [hr.2,hz'.2,ht.2]⟩
    (Or.inl ⟨by linarith [ha'.1,ht.1],hr.1⟩)).1.mpr (by linarith [hz'.2,ht.2])

end
end ViramelisIV
#print axioms ViramelisIV.perfect_critical_energy_identifies_limit
#print axioms ViramelisIV.strip_potential_strict_mono_right_of_root
#print axioms ViramelisIV.strip_potential_strict_mono_lower_inward
#print axioms ViramelisIV.strip_potential_strict_anti_upper_inward
