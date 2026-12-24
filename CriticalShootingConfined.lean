module
public import ShootingFamilyCoordinates

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem critical_shooting_energy_interval (x m : ℝ→ℝ) (s t b H c η l : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hf : activeF b H c l=0) (hst : s≤t)
    (hstate : ∀ u∈Icc s t,(0<x u ∧ x u<1) ∧ (0<m u ∧ m u<b))
    (hxd : ∀ u∈Icc s t,HasDerivAt x (X (x u)*shootingG b H c η (m u)) u)
    (hmd : ∀ u∈Icc s t,HasDerivAt m (shootingW b (shootingK0 b) x m u) u) :
    activeEnergy b l (shootingK0 b) η (x t) (m t)=activeEnergy b l (shootingK0 b) η (x s) (m s) := by
  rcases eq_or_lt_of_le hst with e|e
  · rw [e]
  · have hD : ∀ u∈Icc s t,HasDerivAt (fun z=>activeEnergy b l (shootingK0 b) η (x z) (m z)) 0 u := by
      intro u hu
      have hh := shooting_energy_derivative_rescaled x m u b H c (shootingK0 b) η l hb hη hf
        (hstate u hu).1 (hstate u hu).2 (hxd u hu) (hmd u hu)
      simpa only [shootingF_critical_constant,sub_self,zero_mul] using hh
    exact derivative_zero_endpoint_eq _ s t e (fun u hu=>(hD u hu).continuousAt.continuousWithinAt)
      (fun u hu=>hD u ⟨hu.1.le,hu.2.le⟩)

theorem critical_clipped_shooting_confined (x m : ℝ→ℝ) (A N a b l H c η : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A ∧ A<a) (ha : a<l) (hl : l<N ∧ N<b)
    (hk : 0<shootingK0 b ∧ shootingK0 b<1) (hη : 0<η) (hf : activeF b H c l=0)
    (hN : stripPotential b l η a<stripPotential b l η N)
    (hstart : m 0=a ∧ x 0=shootingK0 b)
    (hcm : Continuous m) (hxin : ∀ t≥0,0<x t ∧ x t<1)
    (hxd : ∀ t≥0,m t∈Icc A N → HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,m t∈Icc A N → HasDerivAt m (shootingW b (shootingK0 b) x m t) t) :
    (∀ t≥0,m t∈Ioo A N) ∧
    ∀ t≥0,activeEnergy b l (shootingK0 b) η (x t) (m t)=stripPotential b l η a-stripPotential b l η l := by
  have ha' : a∈Ioo A N := ⟨hA.2,lt_trans ha hl.1⟩
  have hPA : stripPotential b l η a<stripPotential b l η A :=
    strip_potential_strict_anti_lower b l η hb hη ⟨by linarith [hA.1,hA.2,ha],lt_trans hl.1 hl.2⟩
      ⟨hA.1,lt_trans hA.2 ha⟩ ⟨by linarith [hA.1,hA.2],ha⟩ hA.2
  have henergy (T : ℝ) (hT : 0≤T) (hinside : ∀ u∈Icc 0 T,m u∈Icc A N) :
      activeEnergy b l (shootingK0 b) η (x T) (m T)=stripPotential b l η a-stripPotential b l η l := by
    have hh := critical_shooting_energy_interval x m 0 T b H c η l hb hη hf hT
      (fun u hu=>⟨hxin u hu.1,lt_of_lt_of_le hA.1 (hinside u hu).1,lt_of_le_of_lt (hinside u hu).2 hl.2⟩)
      (fun u hu=>hxd u hu.1 (hinside u hu)) (fun u hu=>hmd u hu.1 (hinside u hu))
    simpa only [hstart.1,hstart.2,activeEnergy,entropy_self_zero,zero_add] using hh
  have hremain : ∀ t≥0,m t∈Ioo A N := by
    by_contra hn
    push Not at hn
    obtain ⟨T,hT,hTout⟩ := hn
    have hnear : ∀ᶠ t in 𝓝 (0:ℝ),m t∈Ioo A N := hcm.continuousAt (Ioo_mem_nhds (by rw [hstart.1]; exact ha'.1) (by rw [hstart.1]; exact ha'.2))
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
    let u:=ε/2
    have hu : 0<u := div_pos hε (by norm_num)
    have hlocal : ∀ t∈Icc 0 u,m t∈Ioo A N := by
      intro t ht
      apply hball
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      unfold u at ht
      linarith [ht.2]
    have huT : u<T := by
      by_contra h
      push Not at h
      exact hTout (hlocal T ⟨hT,h⟩)
    obtain ⟨t,ht,htwall,htbefore⟩ := shooting_first_boundary_contact m 0 u A N hcm hu
      (fun t ht=>hlocal t ⟨ht.1.le,ht.2⟩)
      ⟨T,huT.le,by by_cases h : A<m T; exact Or.inr (le_of_not_gt (fun hn=>hTout ⟨h,hn⟩)); exact Or.inl (le_of_not_gt h)⟩
    have h0t : 0<t := lt_trans hu ht
    have hclosed : ∀ w∈Icc 0 t,m w∈Icc A N := by
      intro w hw
      rcases eq_or_lt_of_le hw.1 with h|h
      · rw [←h,hstart.1]; exact Ioo_subset_Icc_self ha'
      · rcases eq_or_lt_of_le hw.2 with he|he
        · rw [he]; rcases htwall with h'|h'
          · rw [h']; exact ⟨le_rfl,by linarith [hA.2,ha,hl.1]⟩
          · rw [h']; exact ⟨by linarith [hA.2,ha,hl.1],le_rfl⟩
        · exact Ioo_subset_Icc_self (htbefore w ⟨h,he⟩)
    have he := henergy t h0t.le hclosed
    unfold activeEnergy at he
    have hen := entropy_nonnegative (shootingK0 b) (x t) ⟨hk.1.le,hk.2.le⟩ (hxin t h0t.le)
    rcases htwall with h|h
    · rw [h] at he; linarith
    · rw [h] at he; linarith
  exact ⟨hremain,fun t ht=>henergy t ht (fun w hw=>Ioo_subset_Icc_self (hremain w hw.1))⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_shooting_energy_interval
#print axioms ViramelisIV.critical_clipped_shooting_confined
