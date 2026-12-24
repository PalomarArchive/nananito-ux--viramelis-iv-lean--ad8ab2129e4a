module
public import ACLevelBarrier
public import ACPositiveLimitWall
public import ACOutsideThresholds

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem article_ac_lower_low_k_complete (q c η k s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hkNonneg : 0≤k) (hk : k≤shootingDl (leftThreshold q) (rootL q c))
    (hk0 : k<shootingK0 (center q))
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B) :
    ∃ t≥s,center q≤m t := by
  let a:=leftThreshold q
  let b:=center q
  let l:=rootL q c
  let H:=height q
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have ha0 : 0<a := by unfold a leftThreshold; linarith
  obtain ⟨hal,hlb,_,_⟩:=roots_order q c hq hq1.le hc hH
  have hab : a<b := lt_trans hal hlb
  have ha : 0<a ∧ a<1 := ⟨ha0,lt_trans hab hb.2⟩
  have hab2 : 2*b=1+a := by unfold a b leftThreshold center; ring
  have hH' : H=(1-b)^2/2 := by unfold H b height center; ring
  have hf : activeF b H c l=0 := (root_zero q c hH.le).1
  have hI : 0 < inactiveB k a := by
    have hh := (lt_div_iff₀ (show 0<2*b by linarith [hb.1])).mp hk0
    unfold inactiveB
    nlinarith [mul_nonneg hkNonneg (sub_nonneg.mpr hab.le)]
  by_contra hn
  push Not at hn
  have hex : ∃ t≥s,a≤m t := by
    by_cases h : a≤m s
    · exact ⟨s,le_rfl,h⟩
    · obtain ⟨t,ht,hm⟩:=ac_inactive_reaches_wall a b c k η s x m B ha hη hkNonneg hI hsol (le_of_not_ge h)
      exact ⟨t,ht,hm.ge⟩
  obtain ⟨T,hT,hmT⟩:=hex
  have hsolT := ac_filippov_after_mono a b c k η s T x m B hsol hT
  have hbound := ac_no_reentry_below a b c k η T x m B hη hkNonneg hI hsolT hmT
  have hKl : 1/2-k*l+(l-b)≥0 := by
    have h := (div_le_iff₀ (show 0<2*l by linarith [ha0,hal])).mp
      (show a/(2*l)≤1-k by unfold shootingDl at hk; linarith)
    nlinarith
  have hpos (t : ℝ) (ht : T≤t) : 0<activeB b k (x t) l := by
    have h := (hsolT.1 t ht).1.2
    unfold activeB
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hlb)]
  have hml : ∀ t≥T,m t≤l := by
    intro t ht
    by_contra hh
    push Not at hh
    have hs' := ac_filippov_after_mono a b c k η T t x m B hsolT ht
    have hbar := ac_active_level_no_downcross a b c k η t l x m B hal hη hs' hh
      (fun u hu=>hpos u (le_trans ht hu))
    obtain ⟨u,hu,hum⟩:=article_ac_lower_low_k_exit q c η k t x m B hq hq1 hc hH hη hk hk0 hs'
      (fun v hv=>lt_trans hal (hbar v hv))
    exact (not_le_of_gt (hn u (le_trans hT (le_trans ht hu)))) hum
  have hF (v : ℝ) : activeF b H c v=(v-l)*(2*b-v-l)/2 := by unfold activeF at *; nlinarith
  have hneg (t : ℝ) (ht : T≤t) : activeF b H c (m t)≤0 := by
    rw [hF]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hml t ht)) (by linarith [hlb,hml t ht])) (by norm_num)
  have hanti : AntitoneOn x (Ici T) := by
    intro v hv w hw hvw
    have hv' : T≤v := hv
    have hs' := ac_filippov_after_mono a b c k η T v x m B hsolT hv'
    obtain ⟨hxAc,_,hd⟩:=hs'.2 w hvw
    have hd' : ∀ᵐ u ∂volume,u∈Icc v w → deriv x u≤0 := by
      filter_upwards [hd] with u hu
      intro hu'
      have hTu := le_trans hv' hu'.1
      have hxd := (hu hu').1
      rw [fullF_active a b H c (m u) hab2 hH' (hbound u hTu)] at hxd
      rw [hxd.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (hsolT.1 u hTu).1.1.le (sub_nonneg.mpr (hsolT.1 u hTu).1.2.le)) (hneg u hTu)
    have h:=ac_deriv_upper_bound x v w 0 hvw hxAc hd'
    linarith
  obtain ⟨r,hr0,hr1,hxlim⟩:=antitone_tail_limit x T 0 (x T) hanti
    (fun t ht=>⟨(hsolT.1 t ht).1.1.le,hanti (show T∈Ici T by simp) ht ht⟩)
  have hex' : ∃ t≥T,∀ u≥t,a<m u := by
    rcases eq_or_lt_of_le hr0 with he|hr
    · rw [←he] at hxlim
      let p:=inactiveB k a/(2*(b-a))
      have hp : 0<p := div_pos hI (by linarith)
      have hpB : 0<activeB b k p a := by
        have hprod : p*(2*(b-a))=inactiveB k a := by unfold p; field_simp [show b-a≠0 by linarith]
        unfold activeB inactiveB at *
        nlinarith
      obtain ⟨t,ht⟩:=(eventually_atTop.1 ((tendsto_order.mp hxlim).2 p hp))
      let S:=max T t
      have hTS : T≤S := le_max_left _ _
      have htS : t≤S := le_max_right _ _
      obtain ⟨u,hu,hclear⟩:=ac_wall_positive_eventually_clear a b c k η S p x m B ha hab hη
        (ac_filippov_after_mono a b c k η T S x m B hsolT hTS)
        (fun v hv=>hbound v (le_trans hTS hv)) (fun v hv=>(ht v (le_trans htS hv)).le) hpB
      exact ⟨u,le_trans hTS hu,hclear⟩
    · obtain ⟨t,ht,hclear⟩:=ac_positive_x_limit_excludes_wall a b c k η T (x T) r x m B
        ha0 hb hc hη (hsolT.1 T le_rfl).1.2 hr hsolT (fun v hv=>hanti (show T∈Ici T by simp) hv hv) hxlim
      exact ⟨t,ht,fun v hv=>lt_of_le_of_ne (hbound v (le_trans ht hv)) (Ne.symm (hclear v hv))⟩
  obtain ⟨u,hu,hclear⟩:=hex'
  obtain ⟨v,hv,hmv⟩:=article_ac_lower_low_k_exit q c η k u x m B hq hq1 hc hH hη hk hk0
    (ac_filippov_after_mono a b c k η T u x m B hsolT hu) hclear
  exact (not_le_of_gt (hn v (le_trans hT (le_trans hu hv)))) hmv

end
end ViramelisIV
#print axioms ViramelisIV.article_ac_lower_low_k_complete
