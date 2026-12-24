module
public import ACWallEntry
public import ACBelowThresholdClassify
public import ACLowerCycleOrOther

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem article_ac_lower_repelling_all_starts (q c η k s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingDl (leftThreshold q) (rootL q c)<k ∧ k<shootingK0 (center q))
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B) :
    (∃ t≥s,center q≤m t) ∨
    (Tendsto x atTop (𝓝 (nullcline (center q) k (rootL q c))) ∧ Tendsto m atTop (𝓝 (rootL q c))) ∨
    (Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN (leftThreshold q) k))) ∨
    (shootingCriticalParameter q c η<k ∧ ∃ P>0, ∃ T≥s,m T=leftThreshold q ∧
      x T=(1/2-k*leftThreshold q)/(center q-leftThreshold q) ∧
      ∀ t≥T,x (t+P)=x t ∧ m (t+P)=m t) := by
  let a:=leftThreshold q
  let b:=center q
  let l:=rootL q c
  let H:=height q
  have ha : 0<a ∧ a<1 := by unfold a leftThreshold; constructor <;> linarith
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  obtain ⟨hal,hlb,_,_⟩:=roots_order q c hq hq1.le hc hH
  have hab : a<b := lt_trans hal hlb
  have geom:=shooting_parameter_geometry a b l k ⟨ha.1,hal⟩ hlb hb.2 (by unfold a b leftThreshold center; ring) hk
  have hkpos : 0<k := by linarith [geom.2.2.1]
  have hI : 0 < inactiveB k a := by
    have hh := (lt_div_iff₀ (show 0<2*b by linarith [hb.1])).mp hk.2
    unfold inactiveB
    nlinarith [mul_pos hkpos (sub_pos.mpr hab)]
  have sourceLimit (t : ℝ) (h : ∀ u≥t,x u=nullcline b k l ∧ m u=l) :
      Tendsto x atTop (𝓝 (nullcline b k l)) ∧ Tendsto m atTop (𝓝 l) := by
    constructor
    · exact tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop t] with u hu; exact (h u hu).1.symm)
    · exact tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop t] with u hu; exact (h u hu).2.symm)
  rcases ac_inactive_or_wall_entry a b c k η s x m B ha hab hη hkpos.le hI hsol with h|h
  · obtain ⟨t,ht,hm⟩:=h
    have hs' := ac_filippov_after_mono a b c k η s t x m B hsol ht
    rcases lt_trichotomy k (shootingCriticalParameter q c η) with hklt|hke|hkgt
    · rcases ac_lower_below_threshold_classification q c η k t x m B hq hq1 hc hH hη ⟨hk.1,hklt⟩ hs' hm with h|h|h
      · obtain ⟨u,hu,hum⟩:=h
        exact Or.inl ⟨u,le_trans ht hu,hum⟩
      · exact Or.inr (Or.inl (sourceLimit t h))
      · exact Or.inr (Or.inr (Or.inl h))
    · have h' := hs'
      rw [hke] at h'
      have h := ac_lower_critical_threshold_classification q c η t x m B hq hq1 hc hH hη h' hm
      dsimp only at h
      rw [←hke] at h
      rcases h with h|h|h
      · obtain ⟨u,hu,hum⟩:=h
        exact Or.inl ⟨u,le_trans ht hu,hum⟩
      · exact Or.inr (Or.inl (sourceLimit t h))
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases article_ac_lower_cycle_or_other q c η k t x m B hq hq1 hc hH hη ⟨hkgt,hk.2⟩ hs' hm with h|h|h|h
      · obtain ⟨u,hu,hum⟩:=h
        exact Or.inl ⟨u,le_trans ht hu,hum⟩
      · exact Or.inr (Or.inl (sourceLimit t h))
      · exact Or.inr (Or.inr (Or.inl h))
      · obtain ⟨P,hP,T,hT,hrest⟩:=h
        exact Or.inr (Or.inr (Or.inr ⟨hkgt,P,hP,T,le_trans ht hT,hrest⟩))
  · obtain ⟨t,ht,hm,hx⟩:=h
    have hs' := ac_filippov_after_mono a b c k η s t x m B hsol ht
    rcases lt_trichotomy k (shootingCriticalParameter q c η) with hklt|hke|hkgt
    · obtain ⟨u,hu,hum⟩:=ac_below_threshold_wall_escape q c η k t x m B hq hq1 hc hH hη ⟨hk.1,hklt⟩ hs' hm hx
      exact Or.inl ⟨u,le_trans ht hu,hum.le⟩
    · rw [hke] at hs' hx ⊢
      exact Or.inr (Or.inr (Or.inl (ac_critical_wall_to_saddle q c η t x m B hq hq1 hc hH hη hs' hm hx)))
    · obtain ⟨P,Y,N,C,hper⟩:=article_sliding_cycle_exists q c η k hq hq1 hc hH hη ⟨hkgt,hk.2⟩
      obtain ⟨T,hT,hrest⟩:=ac_wall_at_or_above_tangent_cycle a b H c k η P t Y N C x m B
        ha hab hb hη hc hI hper hs' hm hx
      exact Or.inr (Or.inr (Or.inr ⟨hkgt,P,hper.1,T,le_trans ht hT,hrest⟩))

end
end ViramelisIV
#print axioms ViramelisIV.article_ac_lower_repelling_all_starts
