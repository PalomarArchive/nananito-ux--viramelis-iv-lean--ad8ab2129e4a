module
public import UpperHighTail
public import UpperSmallXExplicit

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem upper_no_exit_eventually_below_root (x m : ℝ→ℝ) (s b H c k η u : ℝ)
    (hb : 0<b ∧ b<1) (hu : b<u ∧ u<1) (hη : 0<η) (hk : 0<k)
    (hd : 1/2-k*b<0) (hf : activeF b H c u=0)
    (hp : 0<nullcline b k u ∧ nullcline b k u<1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hno : ∀ t≥s,b<m t)
    (hV : Tendsto (fun t=>activeEnergy b u (nullcline b k u) η (x t) (m t)) atTop atTop) :
    ∃ T≥s,∀ t≥T,m t≤u := by
  let p:=nullcline b k u
  -- the small-x threshold is independent of starting time; choose a concrete bound using the proof's constants.
  let d:=(k*b-1/2)/2
  have hd0 : 0<d := by unfold d; linarith
  let U:=(u+1)/2
  let D:=η*b*(1-U)*d
  let τ:=2/D
  let L:=|H|+|c|+1
  let ε0:=d*Real.exp (-L*τ)
  have he0 : 0<ε0 := mul_pos hd0 (Real.exp_pos _)
  let e:=min ε0 (p/2)
  have he : 0<e := lt_min he0 (div_pos hp.1 (by norm_num))
  have hep : e<p := lt_of_le_of_lt (min_le_right _ _) (by linarith [hp.1])
  have heC : ContinuousOn (binaryEntropyGap p) (Icc e p) := by
    intro z hz
    exact (entropy_deriv p z ⟨lt_of_lt_of_le he hz.1,lt_of_le_of_lt hz.2 hp.2⟩).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn heC).bddAbove
  obtain ⟨T0,hT0⟩:=eventually_atTop.1 (tendsto_atTop.mp hV (K+1))
  let T:=max s T0
  have hT : s≤T := le_max_left _ _
  have hcross : ∀ t≥T,m t=u → p<x t := by
    intro t ht hmu
    by_contra hn
    push Not at hn
    have hxe : x t<e := by
      by_contra hneg
      push Not at hneg
      have hh := hK ⟨x t,⟨hneg,hn⟩,rfl⟩
      have hh' := hT0 t (le_trans (le_max_right _ _) ht)
      change K+1≤activeEnergy b u p η (x t) (m t) at hh'
      unfold activeEnergy at hh'
      rw [hmu] at hh'
      linarith
    have hxt : x t<ε0 := lt_of_lt_of_le hxe (min_le_left _ _)
    -- use the uniform explicit bound, supplied by a strengthened lemma.
    obtain ⟨v,hv,hv'⟩ := upper_small_x_forces_exit_explicit x m t b H c k η u hb hu hη hk hd
      (fun z hz=>hstate z (le_trans hT (le_trans ht hz)))
      (fun z hz=>hxd z (le_trans hT (le_trans ht hz)))
      (fun z hz=>hmd z (le_trans hT (le_trans ht hz))) hmu.le hxt
    exact (not_le_of_gt (hno v (le_trans hT (le_trans ht hv)))) hv'
  by_cases hh : ∃ t≥T,u<m t
  · obtain ⟨t,ht,htm⟩:=hh
    have hhigh : ∀ v≥t,u<m v := by
      intro v hv
      apply positive_crossing_impossible_interval m t v u hv
        (fun z hz=>(hmd z (le_trans hT (le_trans ht hz.1))).continuousAt.continuousWithinAt) htm
      intro z hz hz0
      have hzT := le_trans ht hz.1
      have hx := hcross z hzT hz0
      have hB : 0<activeB b k (x z) (m z) := by
        rw [hz0,activeB_factor b k (x z) u hu.1.ne']
        exact mul_pos (sub_pos.mpr hu.1) (sub_pos.mpr hx)
      have hM : 0<η*M (m z) := mul_pos hη (mul_pos (hstate z (le_trans hT hzT)).2.1 (sub_pos.mpr (hstate z (le_trans hT hzT)).2.2))
      exact ⟨activeMVel b η k (x z) (m z),mul_pos hM hB,hmd z (le_trans hT hzT)⟩
    exact False.elim (upper_high_tail_impossible x m t b H c k η u p hb hu hη hk hd hf hp
      (fun z hz=>hstate z (le_trans hT (le_trans ht hz)))
      (fun z hz=>hxd z (le_trans hT (le_trans ht hz)))
      (fun z hz=>hmd z (le_trans hT (le_trans ht hz))) hV (fun z hz=>(hhigh z hz).le))
  · push Not at hh
    exact ⟨T,hT,hh⟩

end
end ViramelisIV
#print axioms ViramelisIV.upper_no_exit_eventually_below_root
