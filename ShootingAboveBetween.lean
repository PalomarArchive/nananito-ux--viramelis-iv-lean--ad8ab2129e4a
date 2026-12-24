module
public import ShootingTurnBelow

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_height_stays_above_between (x m : ℝ→ℝ) (s t a b l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b)
    (hη : 0<η) (hk : k<shootingK0 b) (hf : activeF b H c l=0)
    (hFa : 0<shootingF b k a) (hFl : shootingF b k l<1)
    (hs : 0≤s) (_hst : s≤t) (hstart : m 0=a ∧ x 0=shootingF b k a)
    (hstate : ∀ u∈Icc 0 t,(0<x u ∧ x u<1) ∧ (a≤m u ∧ m u<b))
    (hxd : ∀ u∈Icc 0 t,HasDerivAt x (X (x u)*shootingG b H c η (m u)) u)
    (hmd : ∀ u∈Icc 0 t,HasDerivAt m (shootingW b k x m u) u)
    (hms : l<m s) (hmt : l<m t) :
    ∀ u∈Icc s t,l<m u := by
  intro u hu
  by_contra hn
  push Not at hn
  have hc : ContinuousOn m (Icc s t) := fun z hz=>(hmd z ⟨le_trans hs hz.1,hz.2⟩).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨u,hu⟩ hc
  have hzl : m z≤l := le_trans (hmin hu) hn
  have hz1 : s<z := lt_of_le_of_ne hz.1 (by intro h; rw [←h] at hzl; linarith)
  have hz2 : z<t := lt_of_le_of_ne hz.2 (by intro h; rw [h] at hzl; linarith)
  have hz0 : 0<z := lt_of_le_of_lt hs hz1
  have hlocal : IsLocalMin m z := by
    show ∀ᶠ v in 𝓝 z,m z≤m v
    filter_upwards [Ioo_mem_nhds hz1 hz2] with v hv
    exact hmin (Ioo_subset_Icc_self hv)
  have hzero : shootingW b k x m z=0 := hlocal.hasDerivAt_eq_zero (hmd z ⟨hz0.le,hz.2⟩)
  have hsub : Icc (0:ℝ) z ⊆ Icc 0 t := Icc_subset_Icc_right hz.2
  have hh := shooting_turn_below_wall x m z a b l H c k η hb ha hl hη hk hf hFa hFl hz0 hstart
    (fun v hv=>⟨(hstate v (hsub hv)).1,lt_of_lt_of_le ha.1 (hstate v (hsub hv)).2.1,(hstate v (hsub hv)).2.2⟩)
    (fun v hv=>hxd v (hsub hv)) (fun v hv=>hmd v (hsub hv)) ⟨hzero,hzl⟩
  exact (not_lt_of_ge (hstate z ⟨hz0.le,hz.2⟩).2.1) hh

end
end ViramelisIV
#print axioms ViramelisIV.shooting_height_stays_above_between
