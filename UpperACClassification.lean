module
public import UpperRepellingClassify
public import ACNoWallSmooth

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem article_ac_upper_no_exit (q c η k s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingK0 (center q)<k ∧ k<shootingDl (leftThreshold q) (rootU q c))
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B)
    :
    (∃ t≥s,m t≤center q) ∨
    (∀ t≥s,x t=nullcline (center q) k (rootU q c) ∧ m t=rootU q c) ∨
    (Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN (leftThreshold q) k))) := by
  let a:=leftThreshold q
  let b:=center q
  let l:=rootU q c
  let H:=height q
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have ha0 : 0<a := by unfold a leftThreshold; linarith
  obtain ⟨hal,hlb,hbl,hl1⟩ := roots_order q c hq hq1.le hc hH
  have hl : b<l ∧ l<1 := ⟨hbl,hl1⟩
  by_cases hEscape : ∃ t≥s,m t≤b
  · exact Or.inl hEscape
  push Not at hEscape
  have hnowall : ∀ t≥s,a<m t := fun t ht=>lt_trans (lt_trans hal hlb) (hEscape t ht)
  have hab : 2*b=1+a := by unfold a b leftThreshold center; ring
  have hH' : H=(1-b)^2/2 := by unfold H b height center; ring
  have hf : activeF b H c l=0 := (root_zero q c hH.le).2
  have hsm := ac_no_wall_smooth x m B s a b H c k η hab hH' hsol hnowall
  by_cases hex : ∃ u>s,x u≠nullcline b k l ∨ m u≠l
  · obtain ⟨u,hu,hne⟩:=hex
    have hh := upper_repelling_path_classification x m u a b H c k η l ha0 hb hl hab hη hf hk
      (fun t ht=>hsol.1 t (le_trans hu.le ht))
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
#print axioms ViramelisIV.article_ac_upper_no_exit
