module
public import CriticalAnnulus

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem strip_potential_strict_anti_lower (b r η : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hr : 0<r ∧ r<b) :
    StrictAntiOn (stripPotential b r η) (Ioo 0 r) := by
  intro u hu v hv huv
  have hd : ∀ t∈Icc u v, HasDerivAt (stripPotential b r η) (-(activeF b 0 0 t-activeF b 0 0 r)/(η*M t*(t-b))) t := by
    intro t ht
    exact strip_potential_deriv b 0 0 η t r hb hη.ne'
      ⟨by linarith [hu.1,ht.1],by linarith [hb.2,hr.2,hv.2,ht.2]⟩ (by linarith [hr.2,hv.2,ht.2])
  apply derivative_negative_endpoint _ _ u v huv (fun t ht=>(hd t ht).continuousAt.continuousWithinAt)
    (fun t ht=>hd t ⟨ht.1.le,ht.2.le⟩)
  intro t ht
  exact (potential_slope_sign b 0 0 η t r hη
    ⟨by linarith [hu.1,ht.1],by linarith [hb.2,hr.2,hv.2,ht.2]⟩
    (Or.inr ⟨by linarith [hr.2,hv.2,ht.2],hr.2⟩)).1.mpr (by linarith [hv.2,ht.2])

theorem lower_potential_left_level_below_wall (a b r η V : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (ha : 0<a ∧ a<r) (hr : r<b)
    (hV : stripPotential b r η r<V ∧ V<stripPotential b r η a) :
    ∃! z, z∈Ioo a r ∧ stripPotential b r η z=V := by
  have hcont : ContinuousOn (stripPotential b r η) (Icc a r) := by
    intro m hm
    exact (strip_potential_deriv b 0 0 η m r hb hη.ne'
      ⟨by linarith [ha.1,hm.1],by linarith [hb.2,hr,hm.2]⟩ (by linarith [hr,hm.2])).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hZ⟩ := intermediate_value_Icc' ha.2.le hcont
    (show V∈Icc (stripPotential b r η r) (stripPotential b r η a) from ⟨hV.1.le,hV.2.le⟩)
  have hza : a<z := lt_of_le_of_ne hz.1 (by intro h; rw [← h] at hZ; linarith [hV.2])
  have hzr : z<r := lt_of_le_of_ne hz.2 (by intro h; rw [h] at hZ; linarith [hV.1])
  refine ⟨z,⟨⟨hza,hzr⟩,hZ⟩,?_⟩
  intro w hw
  exact (strip_potential_strict_anti_lower b r η hb hη ⟨lt_trans ha.1 ha.2,hr⟩).injOn
    ⟨lt_trans ha.1 hw.1.1,hw.1.2⟩ ⟨lt_trans ha.1 hza,hzr⟩ (hw.2.trans hZ.symm)

theorem lower_potential_right_level (b r η V : ℝ)
    (hb : 0<b ∧ b<1) (hr : 0<r ∧ r<b) (hη : 0<η)
    (hV : stripPotential b r η r<V) :
    ∃! z, z∈Ioo r b ∧ stripPotential b r η z=V := by
  have hdiv : Tendsto (stripPotential b r η) (𝓝[<] b) atTop :=
    (strip_potential_diverges_center b r η hb hr.2.ne hη).mono_left (nhdsWithin_mono b (fun a ha=>ne_of_lt ha))
  have hnear : ∀ᶠ z : ℝ in 𝓝[<] b,r<z := nhdsWithin_le_nhds (Ioi_mem_nhds hr.2)
  obtain ⟨z,⟨hzV,hzb⟩,hzr⟩ := (((tendsto_atTop.mp hdiv (V+1)).and self_mem_nhdsWithin).and hnear).exists
  have hcont : ContinuousOn (stripPotential b r η) (Icc r z) := by
    intro m hm
    exact (strip_potential_deriv b 0 0 η m r hb hη.ne'
      ⟨by linarith [hr.1,hm.1],by linarith [hb.2,hzb,hm.2]⟩ (by linarith [hzb,hm.2])).continuousAt.continuousWithinAt
  obtain ⟨w,hw,hW⟩ := intermediate_value_Icc hzr.le hcont
    (show V∈Icc (stripPotential b r η r) (stripPotential b r η z) from ⟨hV.le,by linarith⟩)
  have hwr : r<w := lt_of_le_of_ne hw.1 (by intro h; rw [← h] at hW; linarith)
  have hwb : w<b := lt_of_le_of_lt hw.2 hzb
  refine ⟨w,⟨⟨hwr,hwb⟩,hW⟩,?_⟩
  intro u hu
  exact (strip_potential_strict_mono_lower_inward b r η hb hη hr).injOn hu.1 ⟨hwr,hwb⟩ (hu.2.trans hW.symm)

theorem critical_wall_level_positive (a b r η : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (ha : 0<a ∧ a<r) (hr : r<b) :
    0<stripPotential b r η a-stripPotential b r η r := by
  have h := strip_potential_strict_min b 0 0 η a r hb hη
    ⟨ha.1,by linarith [ha.2,hr,hb.2]⟩ ⟨lt_trans ha.1 ha.2,lt_trans hr hb.2⟩
    (Or.inr ⟨lt_trans ha.2 hr,hr⟩) ha.2.ne
  linarith

theorem critical_wall_tangent_unique (a b r p η x : ℝ)
    (hp : 0<p ∧ p<1) (hx : 0<x ∧ x<1) :
    activeEnergy b r p η x a=stripPotential b r η a-stripPotential b r η r ↔ x=p := by
  constructor
  · intro h
    unfold activeEnergy at h
    by_contra hn
    have hh := entropy_strict_min p x hp hx hn
    rw [entropy_self_zero] at hh
    linarith
  · rintro rfl
    simp [activeEnergy,entropy_self_zero]

theorem critical_wall_above_two_points (a b r p η V : ℝ)
    (hp : 0<p ∧ p<1) (hV : stripPotential b r η a-stripPotential b r η r<V) :
    (∃! x, x∈Ioo 0 p ∧ activeEnergy b r p η x a=V) ∧
    (∃! x, x∈Ioo p 1 ∧ activeEnergy b r p η x a=V) :=
  critical_energy_two_x_branches b r p η a V hp hV

theorem critical_level_regular (b H c k η r x m : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hk : 0<k ∧ k<1) (hd : 1/2-k*b=0)
    (hf : activeF b H c r=0) (hx : 0<x ∧ x<1) (hm : 0<m ∧ m<1) (hr : 0<r ∧ r<1)
    (hstrip : (b<m ∧ b<r) ∨ (m<b ∧ r<b))
    (hV : 0<activeEnergy b r k η x m) :
    activeXVel b H c x m≠0 ∨ activeMVel b η k x m≠0 := by
  have hmb : m≠b := by rcases hstrip with h|h <;> linarith [h.1]
  by_contra hn
  push Not at hn
  have hv := (active_equilibrium b H c k x m η hx hm hη hmb).mp hn
  have hxk : x=k := hv.2.trans (nullcline_critical b k m hmb hd)
  have hmr : m=r := by
    unfold activeF at hv hf
    rcases hstrip with h|h
    · nlinarith [mul_self_nonneg (m-r), mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
    · nlinarith [mul_self_nonneg (m-r),mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
  have he := (critical_energy_zero_iff b r k η x m hb hη hk hx hm hr hstrip).mpr ⟨hxk,hmr⟩
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.strip_potential_strict_anti_lower
#print axioms ViramelisIV.lower_potential_left_level_below_wall
#print axioms ViramelisIV.lower_potential_right_level
#print axioms ViramelisIV.critical_wall_level_positive
#print axioms ViramelisIV.critical_wall_tangent_unique
#print axioms ViramelisIV.critical_wall_above_two_points
#print axioms ViramelisIV.critical_level_regular
