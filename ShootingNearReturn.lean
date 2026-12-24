module
public import ShootingNearBracket

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem clipped_shooting_near_critical_returns (Z : ℝ→ℝ→ℝ×ℝ) (A N a b l H c η : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A ∧ A<a) (ha : a<l) (hl : l<N ∧ N<b)
    (hk : 0<shootingK0 b ∧ shootingK0 b<1) (hab : 2*b=1+a)
    (hη : 0<η) (hf : activeF b H c l=0)
    (hN : stripPotential b l η a<stripPotential b l η N)
    (hZ : ∀ k,Z k 0=(shootingF b k a,a) ∧
      ∀ t,HasDerivAt (Z k) (clippedShootingField A N b H c k η (Z k t)) t) :
    ∃ ε>0, ∀ k∈Ioo (shootingDl a l) (shootingK0 b), |k-shootingK0 b|<ε →
      ∃ T>0,(Z k T).2<a ∧ ∀ t∈Icc 0 T,(Z k t).2∈Ioo A N := by
  let j:=shootingK0 b
  let x:=fun t=>(Z j t).1
  let m:=fun t=>(Z j t).2
  have ha' : 0<a ∧ a<l := ⟨lt_trans hA.1 hA.2,ha⟩
  have hAl : A≤N := by linarith [hA.2,ha,hl.1]
  have hFa : 0<shootingF b j a ∧ shootingF b j a<1 := by unfold j; simpa only [shootingF_critical_constant] using hk
  obtain ⟨hcx,hcm,hxin,hstart,hxd,hmd⟩ := clipped_shooting_family_coordinates Z A N a b H c j η hb hA.1 hAl hl.2 hη hFa hZ
  change m 0=a ∧ x 0=shootingF b j a at hstart
  have hstart' : m 0=a ∧ x 0=shootingK0 b := by unfold j at hstart; simpa only [shootingF_critical_constant] using hstart
  obtain ⟨hinside,T,hT,hreturn⟩ := critical_clipped_shooting_returns x m A N a b l H c η hb hA ha hl hk hη hf hN hstart' hcx hcm hxin hxd hmd
  obtain ⟨U,V,hU,hUT,hTV,hml,hleft,hright⟩ := critical_shooting_turn_bracket x m T A N a b l H c η hb hA.1 hl.2 ha
    ⟨lt_trans ha'.1 ha,lt_trans hl.1 hl.2⟩ hη hf hT hreturn hcm hxin hinside hxd
  have hleft' : shootingK0 b-(Z j U).1<0 := by unfold shootingW at hleft; rw [shootingF_critical_constant] at hleft; exact hleft
  have hright' : 0<shootingK0 b-(Z j V).1 := by unfold shootingW at hright; rw [shootingF_critical_constant] at hright; exact hright
  obtain ⟨ε,hε,hpert⟩ := shooting_near_critical_bracket Z A N a b l H c η T U V hb hA.1 hAl hl.2 hη
    ⟨ha'.1,by linarith [ha,hl.1,hl.2]⟩ hU hUT (lt_trans hUT hTV) hZ hinside hml hleft' hright'
  refine ⟨ε,hε,?_⟩
  intro k hk' hnear
  obtain ⟨hs,hmL,hWl,hWr⟩ := hpert k hnear
  have geom := shooting_parameter_geometry a b l k ha' (lt_trans hl.1 hl.2) hb.2 hab hk'
  have hFa' : 0<shootingF b k a ∧ shootingF b k a<1 := ⟨lt_trans hk.1 geom.2.2.2.2.2.2.2.2.1,geom.2.2.2.2.2.2.2.2.2⟩
  let xk:=fun t=>(Z k t).1
  let mk:=fun t=>(Z k t).2
  obtain ⟨hxk,hck,hxin',hstartk,hxdk,hmdk⟩ := clipped_shooting_family_coordinates Z A N a b H c k η hb hA.1 hAl hl.2 hη hFa' hZ
  let W:=shootingW b k xk mk
  have hW : ContinuousOn W (Icc U V) := by
    intro t ht
    have hh := hs t ⟨le_trans hU.le ht.1,ht.2⟩
    exact (shooting_w_derivative xk mk t b k H c η (lt_trans hh.2 hl.2).ne
      (hxdk t (le_trans hU.le ht.1) (Ioo_subset_Icc_self hh))
      (hmdk t (le_trans hU.le ht.1) (Ioo_subset_Icc_self hh))).continuousAt.continuousWithinAt
  have hWL : W U<0 := hWl
  have hWR : 0<W V := hWr
  obtain ⟨t,ht,htW⟩ := intermediate_value_Icc (le_of_lt (lt_trans hUT hTV)) hW (show (0:ℝ)∈Icc (W U) (W V) from ⟨hWL.le,hWR.le⟩)
  have ht0 : 0<t := lt_of_lt_of_le hU ht.1
  have hFl : shootingF b k l<1 := by
    have hln:=geom.2.2.2.2.2.1
    have hnb:=geom.2.2.2.2.2.2.1
    have hfn:=geom.2.2.2.2.2.2.2.1
    rw [←hfn]
    exact shooting_F_strictMono b k hb.1 hk'.2 ⟨lt_trans ha'.1 ha,lt_trans hl.1 hl.2⟩ ⟨by linarith [ha'.1,ha,hln],hnb⟩ hln
  have hbelow := shooting_turn_below_wall xk mk t a b l H c k η hb ha' (lt_trans hl.1 hl.2) hη hk'.2 hf hFa'.1 hFl ht0
    hstartk
    (fun z hz=>⟨hxin' z hz.1,lt_trans hA.1 (hs z ⟨hz.1,le_trans hz.2 ht.2⟩).1,lt_trans (hs z ⟨hz.1,le_trans hz.2 ht.2⟩).2 hl.2⟩)
    (fun z hz=>hxdk z hz.1 (Ioo_subset_Icc_self (hs z ⟨hz.1,le_trans hz.2 ht.2⟩)))
    (fun z hz=>hmdk z hz.1 (Ioo_subset_Icc_self (hs z ⟨hz.1,le_trans hz.2 ht.2⟩)))
    ⟨htW,(hmL t ht).le⟩
  exact ⟨t,ht0,hbelow,fun z hz=>hs z ⟨hz.1,le_trans hz.2 ht.2⟩⟩

end
end ViramelisIV
#print axioms ViramelisIV.clipped_shooting_near_critical_returns
