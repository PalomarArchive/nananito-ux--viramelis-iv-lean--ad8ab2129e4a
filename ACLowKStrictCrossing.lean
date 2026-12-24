module
public import ACLowerLowKComplete

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_active_depart_upward (a b c k η s r : ℝ) (x m B : ℝ→ℝ)
    (har : a<r) (hη : 0<η)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hm : m s=r) (hpos : 0<activeB b k (x s) r) :
    ∃ t>s,r<m t := by
  let T:=s+1
  have hT : s<T := by unfold T; linarith
  obtain ⟨hxAc,hmAc,hd⟩:=hsol.2 T hT.le
  have hcx : ContinuousOn x (Icc s T) := by simpa only [uIcc_of_le hT.le] using hxAc.continuousOn
  have hcm : ContinuousOn m (Icc s T) := by simpa only [uIcc_of_le hT.le] using hmAc.continuousOn
  let F:=fun t=>activeMVel b η k (x t) (m t)
  have hF : ContinuousOn F (Icc s T) := by unfold F activeMVel M activeB; fun_prop
  have hFs : 0<F s := by
    unfold F activeMVel
    have hh := (hsol.1 s le_rfl).2
    exact mul_pos (mul_pos hη (mul_pos hh.1 (sub_pos.mpr hh.2))) (by rwa [hm])
  let D:=F s/2
  have hD : 0<D := by unfold D; linarith
  have he : ∀ᶠ u in 𝓝[Icc s T] s,a<m u ∧ D<F u := by
    have h1 := continuousWithinAt_const.eventually_lt (hcm s ⟨le_rfl,hT.le⟩) (show a<m s by rwa [hm])
    have h2 := continuousWithinAt_const.eventually_lt (hF s ⟨le_rfl,hT.le⟩) (show D<F s by unfold D; linarith)
    exact h1.and h2
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhdsWithin_iff.mp he
  let u:=min T (s+ε/2)
  have hsu : s<u := lt_min hT (by linarith)
  have huT : u≤T := min_le_left _ _
  have hnear (v : ℝ) (hv : v∈Icc s u) : a<m v ∧ D<F v := by
    apply hball
    refine ⟨?_,⟨hv.1,le_trans hv.2 huT⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1)]
    linarith [min_le_right T (s+ε/2),hv.2]
  have hsub : uIcc s u⊆uIcc s T := by rw [uIcc_of_le hsu.le,uIcc_of_le hT.le]; exact Icc_subset_Icc_right huT
  have hder : ∀ᵐ v ∂volume,v∈Icc s u → D≤deriv m v := by
    filter_upwards [hd] with v hv
    intro hv'
    obtain ⟨_,hmd,hB⟩:=hv ⟨hv'.1,le_trans hv'.2 huT⟩
    rw [hmd.deriv,hB.2.1 (hnear v hv').1]
    exact (hnear v hv').2.le
  have h := ac_deriv_lower_bound m s u D hsu.le (hmAc.mono hsub) hder
  refine ⟨u,hsu,?_⟩
  rw [hm] at h
  linarith [mul_pos hD (sub_pos.mpr hsu)]

theorem article_ac_lower_low_k_strict_crossing (q c η k s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hkNonneg : 0≤k) (hk : k≤shootingDl (leftThreshold q) (rootL q c))
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B) :
    ∃ t≥s,center q<m t := by
  let a:=leftThreshold q
  let b:=center q
  let l:=rootL q c
  have ha0 : 0<a := by unfold a leftThreshold; linarith
  obtain ⟨hal,hlb,_,_⟩:=roots_order q c hq hq1.le hc hH
  have hb : 0<b := by unfold b center; linarith
  have hl : 0<l := lt_trans ha0 hal
  have hab : 2*b=1+a := by unfold a b leftThreshold center; ring
  have hI : a/(2*b)<a/(2*l) := (div_lt_div_iff₀ (show 0<2*b by linarith) (show 0<2*l by linarith)).mpr (by nlinarith [mul_pos ha0 (sub_pos.mpr hlb)])
  have he : 1-a/(2*b)=shootingK0 b := by unfold shootingK0; field_simp [hb.ne']; linarith
  have hk0 : k<shootingK0 b := by
    change k≤1-a/(2*l) at hk
    linarith
  obtain ⟨t,ht,hm⟩:=article_ac_lower_low_k_complete q c η k s x m B hq hq1 hc hH hη hkNonneg hk hk0 hsol
  rcases hm.eq_or_lt with he'|h
  · have hpos : 0<activeB b k (x t) b := by
      unfold activeB
      have hh := (lt_div_iff₀ (show 0<2*b by linarith)).mp hk0
      nlinarith
    obtain ⟨u,hu,hum⟩:=ac_active_depart_upward a b c k η t b x m B (lt_trans hal hlb) hη
      (ac_filippov_after_mono a b c k η s t x m B hsol ht) he'.symm hpos
    exact ⟨u,le_trans ht hu.le,hum⟩
  · exact ⟨t,ht,h⟩

end
end ViramelisIV
#print axioms ViramelisIV.ac_active_depart_upward
#print axioms ViramelisIV.article_ac_lower_low_k_strict_crossing
