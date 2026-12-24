module
public import UpperNoSourceExit
public import LowerLowKExit
public import ACNoWallSmooth

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem article_ac_upper_high_k_exit (q c η k s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingDl (leftThreshold q) (rootU q c)≤k)
    (hk0 : shootingK0 (center q)<k)
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B) :
    ∃ t≥s,m t≤center q := by
  let a:=leftThreshold q
  let b:=center q
  let u:=rootU q c
  let H:=height q
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have ha0 : 0<a := by unfold a leftThreshold; linarith
  obtain ⟨hal,hlb,hbu,hu1⟩:=roots_order q c hq hq1.le hc hH
  have hu : b<u ∧ u<1 := ⟨hbu,hu1⟩
  have hab : 2*b=1+a := by unfold a b leftThreshold center; ring
  have hH' : H=(1-b)^2/2 := by unfold H b height center; ring
  have hf : activeF b H c u=0 := (root_zero q c hH.le).2
  have hkP : 0<k := lt_trans (div_pos (by norm_num) (show 0<2*b by linarith [hb.1])) hk0
  have hd : 1/2-k*b<0 := by
    have hh := (div_lt_iff₀ (show 0<2*b by linarith [hb.1])).mp hk0
    nlinarith
  have hp : 1≤nullcline b k u := by
    have hk' : 1-a/(2*u)≤k := hk
    have hh := (le_div_iff₀ (show 0<2*u by linarith [hb.1,hu.1])).mp (show 1-k≤a/(2*u) by linarith)
    unfold nullcline
    apply (le_div_iff₀ (sub_pos.mpr hu.1)).mpr
    nlinarith
  by_contra hn
  push Not at hn
  have hnowall : ∀ t≥s,a<m t := fun t ht=>lt_trans (lt_trans hal hlb) (hn t ht)
  have hsm := ac_no_wall_smooth x m B s a b H c k η hab hH' hsol hnowall
  let S:=s+1
  have hS : s<S := by unfold S; linarith
  obtain ⟨t,ht,he⟩:=upper_no_source_forces_exit x m S a b H c k η u ha0 hb hu hab hη hkP hd hf hp
    (fun z hz=>hsol.1 z (le_trans hS.le hz))
    (fun z hz=>(hsm z (lt_of_lt_of_le hS hz)).1)
    (fun z hz=>(hsm z (lt_of_lt_of_le hS hz)).2)
  exact (not_le_of_gt (hn t (le_trans hS.le ht))) he

theorem article_ac_lower_low_k_exit (q c η k s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : k≤shootingDl (leftThreshold q) (rootL q c))
    (hk0 : k<shootingK0 (center q))
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B)
    (hnowall : ∀ t≥s,leftThreshold q<m t) :
    ∃ t≥s,center q≤m t := by
  let a:=leftThreshold q
  let b:=center q
  let l:=rootL q c
  let H:=height q
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have ha0 : 0<a := by unfold a leftThreshold; linarith
  obtain ⟨hal,hlb,_,_⟩:=roots_order q c hq hq1.le hc hH
  have ha : 0<a ∧ a<l := ⟨ha0,hal⟩
  have hab : 2*b=1+a := by unfold a b leftThreshold center; ring
  have hH' : H=(1-b)^2/2 := by unfold H b height center; ring
  have hf : activeF b H c l=0 := (root_zero q c hH.le).1
  have hsm := ac_no_wall_smooth x m B s a b H c k η hab hH' hsol hnowall
  let S:=s+1
  have hS : s<S := by unfold S; linarith
  obtain ⟨t,ht,he⟩:=lower_low_k_forces_escape x m S a b H c k η l ha hb hlb hab hη hf hk hk0
    (fun z hz=>⟨(hsol.1 z (le_trans hS.le hz)).1,hnowall z (le_trans hS.le hz),(hsol.1 z (le_trans hS.le hz)).2.2⟩)
    (fun z hz=>(hsm z (lt_of_lt_of_le hS hz)).1)
    (fun z hz=>(hsm z (lt_of_lt_of_le hS hz)).2)
  exact ⟨t,le_trans hS.le ht,he⟩

end
end ViramelisIV
#print axioms ViramelisIV.article_ac_upper_high_k_exit
#print axioms ViramelisIV.article_ac_lower_low_k_exit
