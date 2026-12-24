module
public import ACOutsideThresholds
public import ACLowKStrictCrossing

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_active_depart_downward (a b c k η s r : ℝ) (x m B : ℝ→ℝ)
    (har : a<r) (hη : 0<η)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hm : m s=r) (hneg : activeB b k (x s) r<0) :
    ∃ t>s,m t<r := by
  let T:=s+1
  have hT : s<T := by unfold T; linarith
  obtain ⟨hxAc,hmAc,hd⟩:=hsol.2 T hT.le
  have hcx : ContinuousOn x (Icc s T) := by simpa only [uIcc_of_le hT.le] using hxAc.continuousOn
  have hcm : ContinuousOn m (Icc s T) := by simpa only [uIcc_of_le hT.le] using hmAc.continuousOn
  let F:=fun t=>activeMVel b η k (x t) (m t)
  have hF : ContinuousOn F (Icc s T) := by unfold F activeMVel M activeB; fun_prop
  have hFs : F s<0 := by
    unfold F activeMVel
    have hh := (hsol.1 s le_rfl).2
    exact mul_neg_of_pos_of_neg (mul_pos hη (mul_pos hh.1 (sub_pos.mpr hh.2))) (by rwa [hm])
  let D:=F s/2
  have hD : D<0 := by unfold D; linarith
  have he : ∀ᶠ u in 𝓝[Icc s T] s,a<m u ∧ F u<D := by
    have h1 := continuousWithinAt_const.eventually_lt (hcm s ⟨le_rfl,hT.le⟩) (show a<m s by rwa [hm])
    have h2 := (hF s ⟨le_rfl,hT.le⟩).eventually_lt continuousWithinAt_const (show F s<D by unfold D; linarith)
    exact h1.and h2
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhdsWithin_iff.mp he
  let u:=min T (s+ε/2)
  have hsu : s<u := lt_min hT (by linarith)
  have huT : u≤T := min_le_left _ _
  have hnear (v : ℝ) (hv : v∈Icc s u) : a<m v ∧ F v<D := by
    apply hball
    refine ⟨?_,⟨hv.1,le_trans hv.2 huT⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1)]
    linarith [min_le_right T (s+ε/2),hv.2]
  have hsub : uIcc s u⊆uIcc s T := by rw [uIcc_of_le hsu.le,uIcc_of_le hT.le]; exact Icc_subset_Icc_right huT
  have hder : ∀ᵐ v ∂volume,v∈Icc s u → deriv m v≤D := by
    filter_upwards [hd] with v hv
    intro hv'
    obtain ⟨_,hmd,hB⟩:=hv ⟨hv'.1,le_trans hv'.2 huT⟩
    rw [hmd.deriv,hB.2.1 (hnear v hv').1]
    exact (hnear v hv').2.le
  have h := ac_deriv_upper_bound m s u D hsu.le (hmAc.mono hsub) hder
  refine ⟨u,hsu,?_⟩
  rw [hm] at h
  linarith [mul_neg_of_neg_of_pos hD (sub_pos.mpr hsu)]

theorem article_ac_upper_high_k_strict_crossing (q c η k s:ℝ) (x m B:ℝ→ℝ)
    (hq:1/2<q) (hq1:q<1) (hc:0<c) (hH:c<height q) (hη:0<η)
    (hk:shootingDl (leftThreshold q) (rootU q c)≤k)
    (hk0:shootingK0 (center q)<k)
    (hsol:interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B) :
    ∃ t≥s,m t<center q := by
  obtain ⟨hal,hlb,_,_⟩:=roots_order q c hq hq1.le hc hH
  have hb:0<center q := by unfold center; linarith
  obtain ⟨t,ht,hm⟩:=article_ac_upper_high_k_exit q c η k s x m B hq hq1 hc hH hη hk hk0 hsol
  rcases hm.eq_or_lt with he|h
  · have hneg:activeB (center q) k (x t) (center q)<0 := by
      unfold activeB
      have hh:=(div_lt_iff₀ (show 0<2*center q by linarith)).mp hk0
      nlinarith
    obtain ⟨u,hu,hum⟩:=ac_active_depart_downward (leftThreshold q) (center q) c k η t (center q) x m B
      (lt_trans hal hlb) hη (ac_filippov_after_mono _ _ _ _ _ _ _ _ _ _ hsol ht) he hneg
    exact ⟨u,le_trans ht hu.le,hum⟩
  · exact ⟨t,ht,h⟩

end
end ViramelisIV
#print axioms ViramelisIV.ac_active_depart_downward
#print axioms ViramelisIV.article_ac_upper_high_k_strict_crossing
