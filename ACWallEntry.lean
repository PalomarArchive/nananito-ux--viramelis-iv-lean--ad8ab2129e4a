module
public import ACFirstWall

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_wall_depart_when_both_positive (a b c k η s : ℝ) (x m B : ℝ→ℝ)
    (hη : 0<η) (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hm : m s=a) (hA : 0<activeB b k (x s) a) (hI : 0 < inactiveB k a) :
    ∃ t>s,a<m t := by
  let T:=s+1
  have hT : s<T := by unfold T; linarith
  obtain ⟨hxAc,hmAc,hd⟩:=hsol.2 T hT.le
  have hcx : ContinuousOn x (Icc s T) := by simpa only [uIcc_of_le hT.le] using hxAc.continuousOn
  have hcm : ContinuousOn m (Icc s T) := by simpa only [uIcc_of_le hT.le] using hmAc.continuousOn
  let F:=fun t=>activeMVel b η k (x t) (m t)
  let G:=fun t=>η*M (m t)*inactiveB k (m t)
  have hF : ContinuousOn F (Icc s T) := by unfold F activeMVel M activeB; fun_prop
  have hG : ContinuousOn G (Icc s T) := by unfold G M inactiveB; fun_prop
  have hηM : 0<η*M (m s) := mul_pos hη (mul_pos (hsol.1 s le_rfl).2.1 (sub_pos.mpr (hsol.1 s le_rfl).2.2))
  have hFs : 0<F s := by unfold F activeMVel; exact mul_pos hηM (by rwa [hm])
  have hGs : 0<G s := by unfold G; exact mul_pos hηM (by rwa [hm])
  let D:=min (F s) (G s)/2
  have hD : 0<D := div_pos (lt_min hFs hGs) (by norm_num)
  have hDF : D<F s := by unfold D; linarith [min_le_left (F s) (G s)]
  have hDG : D<G s := by unfold D; linarith [min_le_right (F s) (G s)]
  have he : ∀ᶠ u in 𝓝[Icc s T] s,D<F u ∧ D<G u :=
    (continuousWithinAt_const.eventually_lt (hF s ⟨le_rfl,hT.le⟩) hDF).and
      (continuousWithinAt_const.eventually_lt (hG s ⟨le_rfl,hT.le⟩) hDG)
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhdsWithin_iff.mp he
  let u:=min T (s+ε/2)
  have hsu : s<u := lt_min hT (by linarith)
  have huT : u≤T := min_le_left _ _
  have hnear (v : ℝ) (hv : v∈Icc s u) : D<F v ∧ D<G v := by
    apply hball
    refine ⟨?_,⟨hv.1,le_trans hv.2 huT⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1)]
    linarith [min_le_right T (s+ε/2),hv.2]
  have hsub : uIcc s u⊆uIcc s T := by rw [uIcc_of_le hsu.le,uIcc_of_le hT.le]; exact Icc_subset_Icc_right huT
  have hder : ∀ᵐ v ∂volume,v∈Icc s u → D≤deriv m v := by
    filter_upwards [hd] with v hv
    intro hv'
    obtain ⟨_,hmd,hB⟩:=hv ⟨hv'.1,le_trans hv'.2 huT⟩
    rw [hmd.deriv]
    rcases lt_trichotomy (m v) a with h|h|h
    · rw [hB.1 h]
      exact (hnear v hv').2.le
    · have hB' := (hB.2.2 h).1
      have hηMv : 0≤η*M (m v) := mul_nonneg hη.le (mul_nonneg (hsol.1 v hv'.1).2.1.le (sub_nonneg.mpr (hsol.1 v hv'.1).2.2.le))
      exact le_trans (hnear v hv').1.le (mul_le_mul_of_nonneg_left hB' hηMv)
    · rw [hB.2.1 h]
      exact (hnear v hv').1.le
  have h := ac_deriv_lower_bound m s u D hsu.le (hmAc.mono hsub) hder
  refine ⟨u,hsu,?_⟩
  rw [hm] at h
  linarith [mul_pos hD (sub_pos.mpr hsu)]

theorem ac_inactive_or_wall_entry (a b c k η s : ℝ) (x m B : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hη : 0<η) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hsol : interiorACFilippovAfter a b c k η s x m B) :
    (∃ t≥s,a<m t) ∨ ∃ t≥s,m t=a ∧ (1/2-k*a)/(b-a)≤x t := by
  by_cases hm : a<m s
  · exact Or.inl ⟨s,le_rfl,hm⟩
  · obtain ⟨t,ht,hm'⟩:=ac_inactive_reaches_wall a b c k η s x m B ha hη hk hI hsol (le_of_not_gt hm)
    by_cases h : (1/2-k*a)/(b-a)≤x t
    · exact Or.inr ⟨t,ht,hm',h⟩
    · have hA : 0<activeB b k (x t) a := by
        have h' := (lt_div_iff₀ (sub_pos.mpr hab)).mp (lt_of_not_ge h)
        unfold activeB
        linarith
      obtain ⟨u,hu,hum⟩:=ac_wall_depart_when_both_positive a b c k η t x m B hη
        (ac_filippov_after_mono a b c k η s t x m B hsol ht) hm' hA hI
      exact Or.inl ⟨u,le_trans ht hu.le,hum⟩

end
end ViramelisIV
#print axioms ViramelisIV.ac_wall_depart_when_both_positive
#print axioms ViramelisIV.ac_inactive_or_wall_entry
