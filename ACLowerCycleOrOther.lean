module
public import ACFirstWall
public import ACAttractingCycle
public import LowerNoWallClassification

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem right_periodic_shift (a b H c k η P s : ℝ) (Y N C : ℝ→ℝ)
    (ha : 0<a) (hb : b<1)
    (hper : slidingPeriodicSolution a b H c k η P Y N C) :
    interiorFilippovAfter a b c k η s (fun t=>Y (t-s)) (fun t=>N (t-s)) (fun t=>C (t-s)) := by
  refine ⟨hper.2.1.comp (continuous_id.sub continuous_const),hper.2.2.1.comp (continuous_id.sub continuous_const),?_,?_,?_,?_⟩
  · intro t _
    obtain ⟨h1,h2,h3,h4⟩:=hper.2.2.2.2.1 (t-s)
    exact ⟨⟨h1,h2⟩,lt_of_lt_of_le ha h3,lt_trans h4 hb⟩
  · intro t _
    exact shift_right_derivative Y s t _ (hper.2.2.2.2.2.1 (t-s))
  · intro t _
    exact shift_right_derivative N s t _ (hper.2.2.2.2.2.2.1 (t-s))
  · intro t _
    exact hper.2.2.2.2.2.2.2.1 (t-s)

theorem ac_wall_at_or_above_tangent_cycle (a b H c k η P s : ℝ) (Y N C x m B : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η) (hc : 0<c)
    (hI : 0 < inactiveB k a) (hper : slidingPeriodicSolution a b H c k η P Y N C)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hm : m s=a) (hstart : (1/2-k*a)/(b-a)≤x s) :
    ∃ T≥s, m T=a ∧ x T=(1/2-k*a)/(b-a) ∧ ∀ t≥T,x (t+P)=x t ∧ m (t+P)=m t := by
  rcases eq_or_lt_of_le hstart with he|hl
  · have hY0 : Y 0=(1/2-k*a)/(b-a) := hper.2.2.2.2.2.2.2.2.1.2.trans (shootingF_at_tangent a b k hb.1 hab)
    have hN0 : N 0=a := hper.2.2.2.2.2.2.2.2.1.1
    have hsol' := right_periodic_shift a b H c k η P s Y N C ha.1 hb.2 hper
    have hmatch := ac_matches_right_filippov a b c k η s x m B (fun t=>Y (t-s)) (fun t=>N (t-s)) (fun t=>C (t-s)) ha.1 hab hb hη hsol hsol'
      (by rw [sub_self,hY0,he]) (by rw [sub_self,hN0,hm])
    refine ⟨s,le_rfl,hm,he.symm,?_⟩
    intro t ht
    have htp : s≤t+P := le_trans ht (le_add_of_nonneg_right hper.1.le)
    have h1 := hmatch (t+P) htp
    have h2 := hmatch t ht
    have hh := hper.2.2.2.1 (t-s)
    rw [show t+P-s=t-s+P by ring] at h1
    exact ⟨h1.1.trans (hh.1.trans h2.1.symm),h1.2.trans (hh.2.trans h2.2.symm)⟩
  · obtain ⟨T,hT,hrest⟩:=ac_wall_to_cycle a b H c k η P s Y N C x m B ha hab hb hη hc hI hper hsol hm hl
    exact ⟨T,hT.le,hrest⟩

theorem article_ac_lower_cycle_or_other (q c η k s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingCriticalParameter q c η<k ∧ k<shootingK0 (center q))
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B)
    (hstart : leftThreshold q<m s) :
    (∃ t≥s,center q≤m t) ∨
    (∀ t≥s,x t=nullcline (center q) k (rootL q c) ∧ m t=rootL q c) ∨
    (Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN (leftThreshold q) k))) ∨
    (∃ P>0, ∃ T≥s,m T=leftThreshold q ∧
      x T=(1/2-k*leftThreshold q)/(center q-leftThreshold q) ∧
      ∀ t≥T,x (t+P)=x t ∧ m (t+P)=m t) := by
  by_cases hn : ∀ t≥s,leftThreshold q<m t
  · have hk' : shootingDl (leftThreshold q) (rootL q c)<k ∧ k<shootingK0 (center q) :=
      ⟨lt_trans (shooting_critical_parameter_spec q c η hq hq1 hc hH hη).1.1.1 hk.1,hk.2⟩
    rcases article_ac_lower_no_wall q c η k s x m B hq hq1 hc hH hη hk' hsol hn with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · push Not at hn
    obtain ⟨T,hT,hmT⟩:=hn
    have hst : s<T := lt_of_le_of_ne hT (by intro h; linarith [h ▸ hstart,hmT])
    obtain ⟨_,hmAc,_⟩:=hsol.2 T hT
    obtain ⟨v,hv,hmv,hbefore⟩:=ac_first_wall_contact m s T (leftThreshold q) hst hmAc hstart hmT
    have hA := ac_first_wall_approach_nonpositive (leftThreshold q) (center q) c k η s v x m B hη hv.1 hsol hmv hbefore
    obtain ⟨ha,ha1,hb,hb1,hab,_,hI⟩:=article_cycle_parameter_signs q c η k hq hq1 hc hH hη hk
    have hx : (1/2-k*leftThreshold q)/(center q-leftThreshold q)≤x v := by
      apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
      unfold activeB at hA
      linarith
    obtain ⟨P,Y,N,C,hper⟩:=article_sliding_cycle_exists q c η k hq hq1 hc hH hη hk
    obtain ⟨U,hU,hrest⟩:=ac_wall_at_or_above_tangent_cycle (leftThreshold q) (center q) (height q) c k η P v Y N C x m B
      ⟨ha,ha1⟩ hab ⟨hb,hb1⟩ hη hc hI hper
      (ac_filippov_after_mono (leftThreshold q) (center q) c k η s v x m B hsol hv.1.le) hmv hx
    exact Or.inr (Or.inr (Or.inr ⟨P,hper.1,U,le_trans hv.1.le hU,hrest⟩))

end
end ViramelisIV
#print axioms ViramelisIV.right_periodic_shift
#print axioms ViramelisIV.ac_wall_at_or_above_tangent_cycle
#print axioms ViramelisIV.article_ac_lower_cycle_or_other
