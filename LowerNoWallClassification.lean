module
public import LowerRepellingClassify
public import ACNoWallSmooth

@[expose] public section


open Set Filter Metric MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem lower_repelling_no_wall_classification (x m : ℝ→ℝ) (s a b l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hab : 2*b=1+a)
    (hη : 0<η) (hf : activeF b H c l=0)
    (hk : shootingDl a l<k ∧ k<shootingK0 b)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (a<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    (∃ t≥s,b≤m t) ∨ (x s=nullcline b k l ∧ m s=l) ∨
      (Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN a k))) := by
  by_cases hEscape : ∃ t≥s,b≤m t
  · exact Or.inl hEscape
  · push Not at hEscape
    obtain ⟨hk0,hk01,hk1,hk2,hal,hln,hnb,hFn,hFa0,hFa1⟩ := shooting_parameter_geometry a b l k ha hl hb.2 hab hk
    let n:=shootingN a k
    have hn' : 0<n ∧ n<b := ⟨lt_trans ha.1 (lt_trans hal hln),hnb⟩
    have hN : (1-k)*n=a/2 := by unfold n shootingN; field_simp [show 1-k≠0 by linarith]
    have hstate' : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1) := by
      intro t ht
      exact ⟨(hstate t ht).1,lt_trans ha.1 (hstate t ht).2.1,(hstate t ht).2.2⟩
    have hnUpper : ∀ t≥s,m t≤n := by
      intro t ht
      by_contra hn
      push Not at hn
      obtain ⟨u,hu,hu'⟩:=lower_escape_from_above_n x m t a b n k η hb hn' hk2 hη hab hN hn
        (fun v hv=>hstate' v (le_trans ht hv)) (fun v hv=>hmd v (le_trans ht hv))
      exact (not_le_of_gt (hEscape u (le_trans ht hu))) hu'
    by_cases hzero : x s=nullcline b k l ∧ m s=l
    · exact Or.inr (Or.inl hzero)
    · have hnot : x s≠nullcline b k l ∨ m s≠l := not_and_or.mp hzero
      have hF0 : 0<shootingF b k a := lt_trans (by linarith [hk0]) hFa0
      exact Or.inr (Or.inr (lower_repelling_confined_limit x m s a b l n H c k η hb ha ⟨hln,hnb⟩ hη hk.2 hf hF0 hFn
        (fun t ht=>⟨(hstate t ht).1,(hstate t ht).2.1.le,hnUpper t ht⟩) hnot hxd hmd))

theorem article_ac_lower_no_wall (q c η k s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingDl (leftThreshold q) (rootL q c)<k ∧ k<shootingK0 (center q))
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B)
    (hnowall : ∀ t≥s,leftThreshold q<m t) :
    (∃ t≥s,center q≤m t) ∨
    (∀ t≥s,x t=nullcline (center q) k (rootL q c) ∧ m t=rootL q c) ∨
    (Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN (leftThreshold q) k))) := by
  let a:=leftThreshold q
  let b:=center q
  let l:=rootL q c
  let H:=height q
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have ha0 : 0<a := by unfold a leftThreshold; linarith
  obtain ⟨hal,hlb,_,_⟩ := roots_order q c hq hq1.le hc hH
  have ha : 0<a ∧ a<l := ⟨ha0,hal⟩
  have hab : 2*b=1+a := by unfold a b leftThreshold center; ring
  have hH' : H=(1-b)^2/2 := by unfold H b height center; ring
  have hf : activeF b H c l=0 := (root_zero q c hH.le).1
  have hsm := ac_no_wall_smooth x m B s a b H c k η hab hH' hsol hnowall
  by_cases hex : ∃ u>s,x u≠nullcline b k l ∨ m u≠l
  · obtain ⟨u,hu,hne⟩:=hex
    have hh := lower_repelling_no_wall_classification x m u a b l H c k η hb ha hlb hab hη hf hk
      (fun t ht=>⟨(hsol.1 t (le_trans hu.le ht)).1,hnowall t (le_trans hu.le ht),(hsol.1 t (le_trans hu.le ht)).2.2⟩)
      (fun t ht=>(hsm t (lt_of_lt_of_le hu ht)).1) (fun t ht=>(hsm t (lt_of_lt_of_le hu ht)).2)
    rcases hh with h|h|h
    · obtain ⟨t,ht,he⟩:=h
      exact Or.inl ⟨t,le_trans hu.le ht,he⟩
    · exact False.elim (hne.elim (fun hne'=>hne' h.1) (fun hne'=>hne' h.2))
    · exact Or.inr (Or.inr h)
  · push Not at hex
    right; left
    intro t ht
    rcases eq_or_lt_of_le ht with he|hl
    · subst t
      obtain ⟨hx,hm,_⟩:=hsol.2 (s+1) (by linarith)
      have hcx : ContinuousWithinAt x (Icc s (s+1)) s := by
        apply (show ContinuousOn x (Icc s (s+1)) from by simpa only [uIcc_of_le (by linarith : s≤s+1)] using hx.continuousOn)
        exact ⟨le_rfl,by linarith⟩
      have hcm : ContinuousWithinAt m (Icc s (s+1)) s := by
        apply (show ContinuousOn m (Icc s (s+1)) from by simpa only [uIcc_of_le (by linarith : s≤s+1)] using hm.continuousOn)
        exact ⟨le_rfl,by linarith⟩
      have hN : NeBot (𝓝[>] s) := inferInstance
      have hsub : 𝓝[>] s ≤ 𝓝[Icc s (s+1)] s := by
        apply le_inf nhdsWithin_le_nhds
        rw [le_principal_iff]
        filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show s<s+1 by linarith))] with u hu hu'
        exact ⟨hu.le,hu'.le⟩
      have hxlim : Tendsto x (𝓝[>] s) (𝓝 (x s)) := hcx.mono_left hsub
      have hmlim : Tendsto m (𝓝[>] s) (𝓝 (m s)) := hcm.mono_left hsub
      have hxconst : Tendsto x (𝓝[>] s) (𝓝 (nullcline b k l)) := tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u hu; exact (hex u hu).1.symm)
      have hmconst : Tendsto m (𝓝[>] s) (𝓝 l) := tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u hu; exact (hex u hu).2.symm)
      exact ⟨tendsto_nhds_unique hxlim hxconst,tendsto_nhds_unique hmlim hmconst⟩
    · exact hex t hl

end
end ViramelisIV
#print axioms ViramelisIV.lower_repelling_no_wall_classification
#print axioms ViramelisIV.article_ac_lower_no_wall
