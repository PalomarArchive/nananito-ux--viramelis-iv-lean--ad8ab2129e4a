module
public import ShootingBelowRightEscape
public import ACWallSaddle

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_below_threshold_wall_escape (q c η k s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingDl (leftThreshold q) (rootL q c)<k ∧ k<shootingCriticalParameter q c η)
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B)
    (hm : m s=leftThreshold q)
    (hx : (1/2-k*leftThreshold q)/(center q-leftThreshold q)≤x s) :
    ∃ t≥s,center q<m t := by
  let a:=leftThreshold q
  let b:=center q
  let l:=rootL q c
  let H:=height q
  let kstar:=shootingCriticalParameter q c η
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have ha0 : 0<a := by unfold a leftThreshold; linarith
  obtain ⟨hal,hlb,_,_⟩:=roots_order q c hq hq1.le hc hH
  have ha : 0<a ∧ a<l := ⟨ha0,hal⟩
  have hab : a<b := lt_trans hal hlb
  have hab2 : 2*b=1+a := by unfold a b leftThreshold center; ring
  have hH' : H=(1-b)^2/2 := by unfold H b height center; ring
  have hf : activeF b H c l=0 := (root_zero q c hH.le).1
  have hstar := (shooting_critical_parameter_spec q c η hq hq1 hc hH hη).1
  have hk' : k∈Ioo (shootingDl a l) (shootingK0 b) := ⟨hk.1,lt_trans hk.2 hstar.1.2⟩
  have geom := shooting_parameter_geometry a b l k ha hlb hb.2 hab2 hk'
  have hI : 0 < inactiveB k a := by
    have hh := (lt_div_iff₀ (show 0<2*b by linarith [hb.1])).mp hk'.2
    have hk0 := geom.2.2.1
    unfold inactiveB
    nlinarith [mul_pos (show 0<k by linarith) (sub_pos.mpr hab)]
  obtain ⟨Y,N,C,href,hY,hN,t,ht,htm⟩ :=
    shooting_below_threshold_right_escape a b l H c η kstar k hb ha hlb hab2 hH' hη hf hstar hk
  obtain ⟨T,hT,hmT,hxT,hmatch⟩:=ac_wall_to_right_reference a b c k η s Y N C x m B
    ⟨ha0,lt_trans hab hb.2⟩ hab hb hη hc hI href hY hN hsol hm hx
  have hTt : T≤T+t := le_add_of_nonneg_right ht.le
  refine ⟨T+t,le_trans hT hTt,?_⟩
  have he := (hmatch (T+t) hTt).2
  rw [show T+t-T=t by ring] at he
  rw [he]
  exact htm

theorem ac_lower_below_threshold_classification (q c η k s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingDl (leftThreshold q) (rootL q c)<k ∧ k<shootingCriticalParameter q c η)
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B)
    (hstart : leftThreshold q<m s) :
    (∃ t≥s,center q≤m t) ∨
    (∀ t≥s,x t=nullcline (center q) k (rootL q c) ∧ m t=rootL q c) ∨
    (Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN (leftThreshold q) k))) := by
  by_cases hn : ∀ t≥s,leftThreshold q<m t
  · have hk' : shootingDl (leftThreshold q) (rootL q c)<k ∧ k<shootingK0 (center q) :=
      ⟨hk.1,lt_trans hk.2 (shooting_critical_parameter_spec q c η hq hq1 hc hH hη).1.1.2⟩
    exact article_ac_lower_no_wall q c η k s x m B hq hq1 hc hH hη hk' hsol hn
  · push Not at hn
    obtain ⟨T,hT,hmT⟩:=hn
    have hst : s<T := lt_of_le_of_ne hT (by intro h; linarith [h ▸ hstart,hmT])
    obtain ⟨_,hmAc,_⟩:=hsol.2 T hT
    obtain ⟨v,hv,hmv,hbefore⟩:=ac_first_wall_contact m s T (leftThreshold q) hst hmAc hstart hmT
    have hA := ac_first_wall_approach_nonpositive (leftThreshold q) (center q) c k η s v x m B hη hv.1 hsol hmv hbefore
    have hab : leftThreshold q<center q := by unfold leftThreshold center; linarith
    have hx : (1/2-k*leftThreshold q)/(center q-leftThreshold q)≤x v := by
      apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
      unfold activeB at hA
      linarith
    obtain ⟨t,ht,htm⟩:=ac_below_threshold_wall_escape q c η k v x m B hq hq1 hc hH hη hk
      (ac_filippov_after_mono (leftThreshold q) (center q) c k η s v x m B hsol hv.1.le) hmv hx
    exact Or.inl ⟨t,le_trans hv.1.le ht,htm.le⟩

theorem ac_lower_critical_threshold_classification (q c η s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c (shootingCriticalParameter q c η) η s x m B)
    (hstart : leftThreshold q<m s) :
    let k:=shootingCriticalParameter q c η
    (∃ t≥s,center q≤m t) ∨
    (∀ t≥s,x t=nullcline (center q) k (rootL q c) ∧ m t=rootL q c) ∨
    (Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN (leftThreshold q) k))) := by
  dsimp only
  let k:=shootingCriticalParameter q c η
  by_cases hn : ∀ t≥s,leftThreshold q<m t
  · have hk := (shooting_critical_parameter_spec q c η hq hq1 hc hH hη).1.1
    exact article_ac_lower_no_wall q c η k s x m B hq hq1 hc hH hη hk hsol hn
  · push Not at hn
    obtain ⟨T,hT,hmT⟩:=hn
    have hst : s<T := lt_of_le_of_ne hT (by intro h; linarith [h ▸ hstart,hmT])
    obtain ⟨_,hmAc,_⟩:=hsol.2 T hT
    obtain ⟨v,hv,hmv,hbefore⟩:=ac_first_wall_contact m s T (leftThreshold q) hst hmAc hstart hmT
    have hA := ac_first_wall_approach_nonpositive (leftThreshold q) (center q) c k η s v x m B hη hv.1 hsol hmv hbefore
    have hab : leftThreshold q<center q := by unfold leftThreshold center; linarith
    have hx : (1/2-k*leftThreshold q)/(center q-leftThreshold q)≤x v := by
      apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
      unfold activeB at hA
      linarith
    exact Or.inr (Or.inr (ac_critical_wall_to_saddle q c η v x m B hq hq1 hc hH hη
      (ac_filippov_after_mono (leftThreshold q) (center q) c k η s v x m B hsol hv.1.le) hmv hx))

end
end ViramelisIV
#print axioms ViramelisIV.ac_below_threshold_wall_escape
#print axioms ViramelisIV.ac_lower_below_threshold_classification
#print axioms ViramelisIV.ac_lower_critical_threshold_classification
