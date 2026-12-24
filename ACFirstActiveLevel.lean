module
public import ACFirstWall

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section
theorem ac_first_active_level_approach_nonpositive (a b c k η s T r : ℝ) (x m B : ℝ→ℝ)
    (har : a<r) (hη : 0<η) (hT : s<T)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hm : m T=r) (hbefore : ∀ t∈Ico s T,r<m t) :
    activeB b k (x T) r≤0 := by
  by_contra hn
  push Not at hn
  obtain ⟨hxAc,hmAc,hd⟩:=hsol.2 T hT.le
  have hcx : ContinuousOn x (Icc s T) := by simpa only [uIcc_of_le hT.le] using hxAc.continuousOn
  have hcm : ContinuousOn m (Icc s T) := by simpa only [uIcc_of_le hT.le] using hmAc.continuousOn
  let F:=fun t=>activeMVel b η k (x t) (m t)
  have hF : ContinuousOn F (Icc s T) := by unfold F activeMVel M activeB; fun_prop
  have hpos : 0<F T := by
    unfold F activeMVel
    have hh := (hsol.1 T hT.le).2
    exact mul_pos (mul_pos hη (mul_pos hh.1 (sub_pos.mpr hh.2))) (by rwa [hm])
  let δ:=F T/2
  have hδ : 0<δ := div_pos hpos (by norm_num)
  have he : ∀ᶠ u in 𝓝[Icc s T] T,δ<F u := continuousWithinAt_const.eventually_lt (hF T ⟨hT.le,le_rfl⟩) (by unfold δ; linarith)
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhdsWithin_iff.mp he
  let v:=max s (T-ε/2)
  have hvs : s≤v := le_max_left _ _
  have hvT : v<T := max_lt hT (by linarith)
  have hnear (u : ℝ) (hu : u∈Icc v T) : δ<F u := by
    apply hball
    refine ⟨?_,⟨le_trans hvs hu.1,hu.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2)]
    linarith [le_max_right s (T-ε/2),hu.1]
  have hsub : uIcc v T ⊆ uIcc s T := by rw [uIcc_of_le hvT.le,uIcc_of_le hT.le]; exact Icc_subset_Icc_left hvs
  have hAc:=hmAc.mono hsub
  -- Exclude the endpoint T, which has measure zero.
  have hneq : ∀ᵐ u : ℝ ∂volume,u≠T := by
    rw [ae_iff]
    simp
  have hder : ∀ᵐ u ∂volume,u∈Icc v T → δ≤deriv m u := by
    filter_upwards [hd,hneq] with u hu hne
    intro hu'
    have hI : u∈Icc s T := ⟨le_trans hvs hu'.1,hu'.2⟩
    obtain ⟨_,hmd,hB⟩:=hu hI
    rw [hmd.deriv,hB.2.1 (lt_trans har (hbefore u ⟨hI.1,lt_of_le_of_ne hu'.2 hne⟩))]
    exact (hnear u hu').le
  have hh:=ac_deriv_lower_bound m v T δ hvT.le hAc hder
  have hmV := hbefore v ⟨hvs,hvT⟩
  linarith [mul_pos hδ (sub_pos.mpr hvT)]


end
end ViramelisIV
#print axioms ViramelisIV.ac_first_active_level_approach_nonpositive
