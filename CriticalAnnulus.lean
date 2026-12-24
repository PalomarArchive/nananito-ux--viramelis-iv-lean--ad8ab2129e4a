module
public import ActiveUpperComplete
public import ShootingUnique

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem strip_potential_diverges_one (b r η : ℝ)
    (hb : 0<b ∧ b<1) (hr : b<r ∧ r<1) (hη : 0<η) :
    Tendsto (stripPotential b r η) (𝓝[≠] 1) atTop := by
  have hpB : 0<potentialB b r := by
    unfold potentialB
    apply div_pos _ (sub_pos.mpr hb.2)
    nlinarith [mul_pos (sub_pos.mpr hr.2) (show 0<1+r-2*b by linarith [hb.2,hr.1])]
  have hd : Tendsto (fun m:ℝ=>1-m) (𝓝[≠] 1) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous fun m:ℝ=>1-m := continuous_const.sub continuous_id
      have hh : Tendsto (fun m:ℝ=>1-m) (𝓝 1) (𝓝 (1-1)) := hcont.continuousAt.tendsto
      simpa using hh.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (1:ℝ) ≤ 𝓝 1)
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact sub_ne_zero.mpr (Ne.symm hm)
  have hlog : Tendsto (fun m:ℝ=>Real.log (1-m)) (𝓝[≠] 1) atBot := Real.tendsto_log_nhdsNE_zero.comp hd
  have hlarge := hlog.const_mul_atBot_of_neg (neg_lt_zero.mpr hpB)
  have h1 : Tendsto (fun m=>potentialA b r * Real.log m) (𝓝[≠] 1)
      (𝓝 (potentialA b r*Real.log 1)) :=
    ((Real.continuousAt_log (one_ne_zero : (1:ℝ)≠0)).tendsto.mono_left nhdsWithin_le_nhds).const_mul _
  have h2 : Tendsto (fun m:ℝ=>m-b) (𝓝[≠] 1) (𝓝 (1-b)) :=
    (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun m=>potentialC b r*Real.log (m-b)) (𝓝[≠] 1)
      (𝓝 (potentialC b r*Real.log (1-b))) :=
    ((Real.continuousAt_log (sub_ne_zero.mpr hb.2.ne')).tendsto.comp h2).const_mul _
  have hsum := (h1.add_atTop hlarge).atTop_add h3
  have hfinal := hsum.atTop_div_const (show 0<2*η by positivity)
  convert hfinal using 1
  funext m
  unfold stripPotential
  ring

theorem upper_potential_left_level (b r η V : ℝ)
    (hb : 0<b ∧ b<1) (hr : b<r ∧ r<1) (hη : 0<η)
    (hV : stripPotential b r η r<V) :
    ∃! z, z∈Ioo b r ∧ stripPotential b r η z=V := by
  have hdiv : Tendsto (stripPotential b r η) (𝓝[>] b) atTop := (strip_potential_diverges_center b r η hb hr.1.ne' hη).mono_left
    (nhdsWithin_mono b (fun a ha=>ne_of_gt ha))
  have hnear : ∀ᶠ z : ℝ in 𝓝[>] b,z<r := nhdsWithin_le_nhds (Iio_mem_nhds hr.1)
  have he := ((tendsto_atTop.mp hdiv (V+1)).and self_mem_nhdsWithin).and hnear
  obtain ⟨z,⟨hzV,hzb⟩,hzr⟩ := he.exists
  have hcont : ContinuousOn (stripPotential b r η) (Icc z r) := by
    intro m hm
    exact (strip_potential_deriv b 0 0 η m r hb hη.ne'
      ⟨by linarith [hb.1,hzb,hm.1],by linarith [hr.2,hm.2]⟩ (by linarith [hzb,hm.1])).continuousAt.continuousWithinAt
  obtain ⟨w,hw,hW⟩ := intermediate_value_Icc' hzr.le hcont
    (show V∈Icc (stripPotential b r η r) (stripPotential b r η z) from ⟨hV.le,by linarith⟩)
  have hwr : w<r := lt_of_le_of_ne hw.2 (by intro h; rw [h] at hW; linarith)
  have hwb : b<w := lt_of_lt_of_le hzb hw.1
  refine ⟨w,⟨⟨hwb,hwr⟩,hW⟩,?_⟩
  intro u hu
  exact (strip_potential_strict_anti_upper_inward b r η hb hη hr).injOn hu.1 ⟨hwb,hwr⟩ (hu.2.trans hW.symm)

theorem upper_potential_right_level (b r η V : ℝ)
    (hb : 0<b ∧ b<1) (hr : b<r ∧ r<1) (hη : 0<η)
    (hV : stripPotential b r η r<V) :
    ∃! z, z∈Ioo r 1 ∧ stripPotential b r η z=V := by
  have hdiv : Tendsto (stripPotential b r η) (𝓝[<] 1) atTop := (strip_potential_diverges_one b r η hb hr hη).mono_left
    (nhdsWithin_mono 1 (fun a ha=>ne_of_lt ha))
  have hnear : ∀ᶠ z : ℝ in 𝓝[<] 1,r<z := nhdsWithin_le_nhds (Ioi_mem_nhds hr.2)
  have he := ((tendsto_atTop.mp hdiv (V+1)).and self_mem_nhdsWithin).and hnear
  obtain ⟨z,⟨hzV,hz1⟩,hzr⟩ := he.exists
  have hcont : ContinuousOn (stripPotential b r η) (Icc r z) := by
    intro m hm
    exact (strip_potential_deriv b 0 0 η m r hb hη.ne'
      ⟨by linarith [hb.1,hr.1,hm.1],by linarith [hz1,hm.2]⟩ (by linarith [hr.1,hm.1])).continuousAt.continuousWithinAt
  obtain ⟨w,hw,hW⟩ := intermediate_value_Icc hzr.le hcont
    (show V∈Icc (stripPotential b r η r) (stripPotential b r η z) from ⟨hV.le,by linarith⟩)
  have hwr : r<w := lt_of_le_of_ne hw.1 (by intro h; rw [← h] at hW; linarith)
  have hw1 : w<1 := lt_of_le_of_lt hw.2 hz1
  refine ⟨w,⟨⟨hwr,hw1⟩,hW⟩,?_⟩
  intro u hu
  exact (strip_potential_strict_mono_right_of_root b r η hb hη hr).injOn hu.1 ⟨hwr,hw1⟩ (hu.2.trans hW.symm)

theorem active_critical_energy_constant (x m : ℝ→ℝ) (s t b H c k η r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0)
    (hst : s<t) (hstate : ∀ u∈Icc s t,(0<x u ∧ x u<1) ∧ (0<m u ∧ m u<1) ∧ m u≠b)
    (hxd : ∀ u∈Icc s t,HasDerivAt x (activeXVel b H c (x u) (m u)) u)
    (hmd : ∀ u∈Icc s t,HasDerivAt m (activeMVel b η k (x u) (m u)) u) :
    activeEnergy b r k η (x t) (m t)=activeEnergy b r k η (x s) (m s) := by
  have hder : ∀ u∈Icc s t, HasDerivAt (fun z=>activeEnergy b r k η (x z) (m z)) 0 u := by
    intro z hz
    exact active_energy_critical_derivative x m z b H c k η r hb hη (hstate z hz).1
      (hstate z hz).2.1 (hstate z hz).2.2 hd hf (hxd z hz) (hmd z hz)
  exact derivative_zero_endpoint_eq _ s t hst (fun u hu=>(hder u hu).continuousAt.continuousWithinAt)
    (fun u hu=>hder u ⟨hu.1.le,hu.2.le⟩)

theorem critical_energy_zero_iff (b r p η x m : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hp : 0<p ∧ p<1) (hx : 0<x ∧ x<1)
    (hm : 0<m ∧ m<1) (hr : 0<r ∧ r<1)
    (hstrip : (b<m ∧ b<r) ∨ (m<b ∧ r<b)) :
    activeEnergy b r p η x m=0 ↔ x=p ∧ m=r := by
  have hE := entropy_nonnegative p x ⟨hp.1.le,hp.2.le⟩ hx
  have hP : stripPotential b r η r≤stripPotential b r η m := by
    rcases eq_or_ne m r with h|h
    · rw [h]
    · exact (strip_potential_strict_min b 0 0 η m r hb hη hm hr hstrip h).le
  constructor
  · intro h
    unfold activeEnergy at h
    have hEn : binaryEntropyGap p x=0 := by linarith
    have hPo : stripPotential b r η r=stripPotential b r η m := by linarith
    constructor
    · by_contra hn
      have hh := entropy_strict_min p x hp hx hn
      rw [entropy_self_zero] at hh
      linarith
    · by_contra hn
      exact (strip_potential_strict_min b 0 0 η m r hb hη hm hr hstrip hn).ne hPo
  · rintro ⟨rfl,rfl⟩
    simp [activeEnergy,entropy_self_zero]

theorem critical_energy_two_x_branches (b r p η m V : ℝ)
    (hp : 0<p ∧ p<1) (hV : stripPotential b r η m-stripPotential b r η r<V) :
    (∃! x, x∈Ioo 0 p ∧ activeEnergy b r p η x m=V) ∧
    (∃! x, x∈Ioo p 1 ∧ activeEnergy b r p η x m=V) := by
  let W := V-(stripPotential b r η m-stripPotential b r η r)
  have hW : 0<W := by dsimp [W]; linarith
  have he (x : ℝ) : activeEnergy b r p η x m=V ↔ binaryEntropyGap p x=W := by
    unfold activeEnergy W
    constructor <;> intro h <;> linarith
  constructor
  · simpa only [he,mem_Ioo] using entropy_left_every_positive_level p W hp hW
  · simpa only [he,mem_Ioo] using entropy_right_every_positive_level p W hp hW

end
end ViramelisIV
#print axioms ViramelisIV.strip_potential_diverges_one
#print axioms ViramelisIV.upper_potential_left_level
#print axioms ViramelisIV.upper_potential_right_level
#print axioms ViramelisIV.active_critical_energy_constant
#print axioms ViramelisIV.critical_energy_zero_iff
#print axioms ViramelisIV.critical_energy_two_x_branches
