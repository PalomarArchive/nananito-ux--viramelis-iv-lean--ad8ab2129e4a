module
public import ShootingAboveActive

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem article_cycle_parameter_signs (q c η k : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingCriticalParameter q c η<k ∧ k<shootingK0 (center q)) :
    0<leftThreshold q ∧ leftThreshold q<1 ∧ 0<center q ∧ center q<1 ∧
    leftThreshold q<center q ∧ 0≤k ∧ 0 < inactiveB k (leftThreshold q) := by
  obtain ⟨hl1,hl2,_,_⟩ := roots_order q c hq hq1.le hc hH
  have ha : 0<leftThreshold q ∧ leftThreshold q<1 := by unfold leftThreshold; constructor <;> linarith
  have hb : 0<center q ∧ center q<1 := by unfold center; constructor <;> linarith
  have hab := lt_trans hl1 hl2
  have hs := (shooting_critical_parameter_spec q c η hq hq1 hc hH hη).1.1.1
  have hd : 0<shootingDl (leftThreshold q) (rootL q c) := by
    unfold shootingDl
    have hh : leftThreshold q/(2*rootL q c)<1 := (div_lt_one (show 0<2*rootL q c by linarith [ha.1])).mpr (by linarith [hl1,ha.1])
    linarith
  have hK0 : k<1/(2*center q) := hk.2
  have hK : k<1/(2*leftThreshold q) := lt_trans hK0
    ((div_lt_div_iff₀ (show 0<2*center q by linarith [hb.1]) (show 0<2*leftThreshold q by linarith [ha.1])).mpr (by linarith))
  have hI : 0 < inactiveB k (leftThreshold q) := by
    unfold inactiveB
    have hh := (lt_div_iff₀ (show 0<2*leftThreshold q by linarith [ha.1])).mp hK
    nlinarith
  exact ⟨ha.1,ha.2,hb.1,hb.2,hab,(lt_trans hd (lt_trans hs hk.1)).le,hI⟩

theorem near_return_eventual_periodicity (a b H c k η U : ℝ) (y n : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1) (hab : a<b)
    (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hη : 0<η) (hc : 0<c) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hseg : returningActiveSegment a b H c k η U y n) :
    ∃ r>0,∀ (x m B : ℝ→ℝ) (s : ℝ),
      interiorFilippovAfter a b c k η s x m B →
      |x s-y U|<r → |m s-a|<r →
      ∃ T>s, m T=a ∧ x T=(1/2-k*a)/(b-a) ∧
        ∀ t≥T,x (t+segmentPeriod a b c k U y)=x t ∧ m (t+segmentPeriod a b c k U y)=m t := by
  have hret := hseg.2.2.2.2.1
  have hA : activeB b k (y U) a < 0 := by
    have hh := (div_lt_iff₀ (sub_pos.mpr hab)).mp hret.2
    unfold activeB
    linarith
  obtain ⟨r,hr,hcap⟩ := local_capture_to_tangent a b c k η (y U) ha hb hab hη hc hA hI
  refine ⟨r,hr,?_⟩
  intro x m B s hsol hx hm
  obtain ⟨T,hT,hmT,hxT⟩ := hcap x m B s hsol.1 hsol.2.1 hsol.2.2.1 hsol.2.2.2.1 hsol.2.2.2.2.1
    hsol.2.2.2.2.2 hx hm
  have hsolT := interior_filippov_after_mono a b c k η s T x m B hsol hT.le
  exact ⟨T,hT,hmT,hxT,segment_path_periodic a b H c k η U T y n x m B ha hab hab2 hH hη hc hk hI hseg hsolT hmT hxT⟩

theorem article_cycle_finite_capture (q c η k : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingCriticalParameter q c η<k ∧ k<shootingK0 (center q)) :
    ∃ (P z r : ℝ),0<P ∧ 0<r ∧
      ∀ (x m B : ℝ→ℝ) (s : ℝ),
        interiorFilippovAfter (leftThreshold q) (center q) c k η s x m B →
        |x s-z|<r → |m s-leftThreshold q|<r →
        ∃ T>s, m T=leftThreshold q ∧ x T=(1/2-k*leftThreshold q)/(center q-leftThreshold q) ∧
          ∀ t≥T,x (t+P)=x t ∧ m (t+P)=m t := by
  obtain ⟨U,y,n,hseg⟩ := article_returning_active_segment q c η k hq hq1 hc hH hη hk
  obtain ⟨ha,ha1,hb,hb1,hab,hk0,hI⟩ := article_cycle_parameter_signs q c η k hq hq1 hc hH hη hk
  have hab2 : 2*center q=1+leftThreshold q := by unfold center leftThreshold; ring
  have hH' : height q=(1-center q)^2/2 := by unfold center height; ring
  obtain ⟨r,hr,hcap⟩ := near_return_eventual_periodicity (leftThreshold q) (center q) (height q) c k η U y n
    ⟨ha,ha1⟩ ⟨hb,hb1⟩ hab hab2 hH' hη hc hk0 hI hseg
  exact ⟨segmentPeriod (leftThreshold q) (center q) c k U y,y U,r,
    lt_trans hseg.1 (segment_period_positive (leftThreshold q) (center q) (height q) c k η U y n hc hseg),hr,hcap⟩

end
end ViramelisIV
#print axioms ViramelisIV.article_cycle_parameter_signs
#print axioms ViramelisIV.near_return_eventual_periodicity
#print axioms ViramelisIV.article_cycle_finite_capture