module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import CriticalCostFields

@[expose] public section


open Set Filter MeasureTheory Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 3000000

def criticalCostIntegralData (q c η : ℝ) (x m E : ℝ→ℝ) (Ik Ic : ℝ) : Prop :=
  let b:=center q
  let H:=height q
  let k:=shootingCriticalParameter q c η
  criticalCostPath q c η x m ∧
  E 0=1 ∧ (∀ t≥0,0<E t) ∧
  (∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t) ∧ 0<Ik ∧ 0<Ic ∧
  Tendsto (fun t=>∫ u in 0..t,E u*shootingH b (m u)*shootingG b H c η (m u)) atTop (𝓝 Ik) ∧
  Tendsto (fun t=>∫ u in 0..t,E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) atTop (𝓝 Ic) ∧
  HasDerivAt (fun z=>shootingCriticalParameter q z η) (Ic/Ik) c

theorem article_critical_cost_data_exists (q c η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η) :
    ∃ (x m E : ℝ→ℝ) (Ik Ic : ℝ),criticalCostIntegralData q c η x m E Ik Ic := by
  obtain ⟨x,m,E,Ik,Ic,hstart,hstate,_,hxd,hmd,_,_,hE0,hEp,hEd,hIk,hIc,hIkL,hIcL,hd⟩ :=
    article_critical_cost_derivative q c η hq hq1 hc hH hη
  exact ⟨x,m,E,Ik,Ic,⟨hstart,hstate,hxd,hmd⟩,hE0,fun t _=>hEp t,hEd,hIk,hIc,hIkL,hIcL,hd⟩

theorem critical_cost_integrals_continuous (x m E : ℝ→ℝ→ℝ) (Ik Ic : ℝ→ℝ) (q c η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hdata : ∀ z∈Ioo 0 (height q),criticalCostIntegralData q z η (x z) (m z) (E z) (Ik z) (Ic z)) :
    ContinuousAt Ik c ∧ ContinuousAt Ic c := by
  let a:=leftThreshold q
  let b:=center q
  let H:=height q
  let k:=fun z=>shootingCriticalParameter q z η
  let P:=fun z t=>(z,k z,x z t,m z t)
  let F:=fun z t=>costSlopeField b (P z t)
  let g:=fun z t=>E z t*costIkField b H η (P z t)
  let h:=fun z t=>E z t*costIcField b η (P z t)
  have ha : 0<a := by unfold a leftThreshold; linarith
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have hvalid : c∈Ioo 0 H := ⟨hc,hH⟩
  have hk := (shooting_critical_parameter_spec q c η hq hq1 hc hH hη).1.1
  obtain ⟨hl1,hl2,_,_⟩ := roots_order q c hq hq1.le hc hH
  have hab : 2*b=1+a := by unfold b a center leftThreshold; ring
  have geom := shooting_parameter_geometry a b (rootL q c) (k c) ⟨ha,hl1⟩ hl2 hb.2 hab hk
  let N:=(shootingN a (k c)+b)/2
  let khi:=(k c+shootingK0 b)/2
  have hnN : shootingN a (k c)<N := by unfold N; linarith [geom.2.2.2.2.2.2.1]
  have hNb : N<b := by unfold N; linarith [geom.2.2.2.2.2.2.1]
  have han : a≤N := by linarith [hl1,geom.2.2.2.2.2.1,hnN]
  have hkhi : k c<khi := by unfold khi; linarith [hk.2]
  have hhi : khi<shootingK0 b := by unfold khi; linarith [hk.2]
  let δ:=(shootingK0 b-khi)/b
  have hδ : 0<δ := div_pos (sub_pos.mpr hhi) hb.1
  obtain ⟨C,hC,hB⟩ := cost_fields_compact_bound a N b H η c (k c) ha han hNb hb.2 hη
  have hpath (z : ℝ) (hz : z∈Ioo 0 H) : criticalCostPath q z η (x z) (m z) := (hdata z hz).1
  have hkC : ContinuousAt k c := (hdata c hvalid).2.2.2.2.2.2.2.2.continuousAt
  have hnC : ContinuousAt (fun z=>shootingN a (k z)) c :=
    ((shootingN_continuous_below_one a (k c) geom.2.2.2.1).continuousAt (Iio_mem_nhds geom.2.2.2.1)).comp hkC
  have e1 : ∀ᶠ z in 𝓝 c,z∈Ioo 0 H := Ioo_mem_nhds hc hH
  have e2 : ∀ᶠ z in 𝓝 c,shootingN a (k z)<N := hnC.eventually_lt continuousAt_const hnN
  have e3 : ∀ᶠ z in 𝓝 c,k z<khi := hkC.eventually_lt continuousAt_const hkhi
  have e4 : ∀ᶠ z in 𝓝 c,z∈Icc (c-1) (c+1) := mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Icc_self
  have e5 : ∀ᶠ z in 𝓝 c,k z∈Icc (k c-1) (k c+1) :=
    hkC.tendsto (mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Icc_self)
  have hnear := e1.and (e2.and (e3.and (e4.and e5)))
  have hnear0 : c∈Ioo 0 H ∧ shootingN a (k c)<N ∧ k c<khi ∧ c∈Icc (c-1) (c+1) ∧ k c∈Icc (k c-1) (k c+1) :=
    ⟨hvalid,hnN,hkhi,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hreg (z : ℝ) (hz : z∈Ioo 0 H ∧ shootingN a (k z)<N ∧ k z<khi ∧ z∈Icc (c-1) (c+1) ∧ k z∈Icc (k c-1) (k c+1)) (t : ℝ) (ht : 0≤t) :
      P z t∈Icc (c-1) (c+1) ×ˢ (Icc (k c-1) (k c+1) ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc a N)) := by
    have hh := (hpath z hz.1).2.1 t ht
    exact ⟨hz.2.2.2.1,hz.2.2.2.2,⟨hh.1.1.le,hh.1.2.le⟩,⟨hh.2.1,le_trans hh.2.2 hz.2.1.le⟩⟩
  have hpoint (t : ℝ) (ht : 0≤t) : ContinuousAt (fun z=>P z t) c := by
    obtain ⟨hx,hm⟩ := critical_cost_path_pointwise x m q c η t hq hq1 hc hH hη ht hpath
    exact continuousAt_id.prodMk (hkC.prodMk (hx.prodMk hm))
  have hfieldAt (t : ℝ) (ht : 0≤t) := cost_fields_continuous b H η (P c t) hb.2 hη
    ⟨lt_of_lt_of_le ha (hreg c hnear0 t ht).2.2.2.1,lt_of_le_of_lt (hreg c hnear0 t ht).2.2.2.2 hNb⟩
  have hFpoint (t : ℝ) (ht : 0≤t) : ContinuousAt (fun z=>F z t) c := by
    exact (show Tendsto (costSlopeField b) (𝓝 (P c t)) (𝓝 (costSlopeField b (P c t))) from (hfieldAt t ht).1).comp (hpoint t ht).tendsto
  have hpCont (z : ℝ) (hz : z∈Ioo 0 H) : ContinuousOn (P z) (Ici 0) := by
    obtain ⟨_,_,hxd,hmd⟩ := hpath z hz
    have hcx : ContinuousOn (x z) (Ici 0) := fun t ht=>(hxd t ht).continuousAt.continuousWithinAt
    have hcm : ContinuousOn (m z) (Ici 0) := fun t ht=>(hmd t ht).continuousAt.continuousWithinAt
    exact continuousOn_const.prodMk (continuousOn_const.prodMk (hcx.prodMk hcm))
  have hfieldC (z : ℝ) (hz : z∈Ioo 0 H ∧ shootingN a (k z)<N ∧ k z<khi ∧ z∈Icc (c-1) (c+1) ∧ k z∈Icc (k c-1) (k c+1)) :
      ContinuousOn (F z) (Ici 0) ∧ ContinuousOn (fun t=>costIkField b H η (P z t)) (Ici 0) ∧
        ContinuousOn (fun t=>costIcField b η (P z t)) (Ici 0) := by
    have hh (t : ℝ) (ht : t∈Ici (0:ℝ)) := cost_fields_continuous b H η (P z t) hb.2 hη
      ⟨lt_of_lt_of_le ha (hreg z hz t ht).2.2.2.1,lt_of_le_of_lt (hreg z hz t ht).2.2.2.2 hNb⟩
    exact ⟨fun t ht=>(hh t ht).1.comp_continuousWithinAt (hpCont z hz.1 t ht),
      fun t ht=>(hh t ht).2.1.comp_continuousWithinAt (hpCont z hz.1 t ht),
      fun t ht=>(hh t ht).2.2.comp_continuousWithinAt (hpCont z hz.1 t ht)⟩
  have hEpoint (t : ℝ) (ht : 0≤t) : ContinuousAt (fun z=>E z t) c := by
    have hI := finite_integral_continuous_of_local_bound F c C t ht
      (by
        filter_upwards [hnear] with z hz
        exact ⟨(hfieldC z hz).1.mono Icc_subset_Ici_self,fun u hu=>(hB (P z u) (hreg z hz u hu.1)).1⟩)
      (fun u hu=>(hFpoint u hu.1).tendsto)
    have hEq (z : ℝ) (hz : z∈Ioo 0 H ∧ shootingN a (k z)<N ∧ k z<khi ∧ z∈Icc (c-1) (c+1) ∧ k z∈Icc (k c-1) (k c+1)) :
        E z t=Real.exp (-(∫ u in 0..t,F z u)) := by
      have hh := hdata z hz.1
      have hcm : ContinuousOn (m z) (Icc 0 t) := fun u hu=>((hh.1).2.2.2 u hu.1).continuousAt.continuousWithinAt
      exact shooting_factor_equals_integral (E z) (m z) b (k z) t ht
        (fun u hu=>lt_of_le_of_lt (hreg z hz u hu.1).2.2.2.2 hNb) hcm hh.2.1
        (fun u hu=>hh.2.2.1 u hu.1) (fun u hu=>hh.2.2.2.1 u hu.1)
    have he : Tendsto (fun z=>Real.exp (-(∫ u in 0..t,F z u))) (𝓝 c) (𝓝 (Real.exp (-(∫ u in 0..t,F c u)))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hI.tendsto.neg)
    change Tendsto (fun z=>E z t) (𝓝 c) (𝓝 (E c t))
    rw [hEq c hnear0]
    apply he.congr'
    filter_upwards [hnear] with z hz
    exact (hEq z hz).symm
  have hEbound (z : ℝ) (hz : z∈Ioo 0 H ∧ shootingN a (k z)<N ∧ k z<khi ∧ z∈Icc (c-1) (c+1) ∧ k z∈Icc (k c-1) (k c+1)) (t : ℝ) (ht : 0≤t) :
      E z t≤Real.exp (-δ*t) := by
    have hh := hdata z hz.1
    have he := shooting_factor_exponential_bound (E z) (m z) b (k z) hb.1 (lt_trans hz.2.2.1 hhi)
      (fun u hu=>⟨hh.2.2.1 u hu,le_trans ha.le (hreg z hz u hu).2.2.2.1,lt_of_le_of_lt (hreg z hz u hu).2.2.2.2 hNb⟩)
      hh.2.1 hh.2.2.2.1 t ht
    apply he.trans
    apply Real.exp_le_exp.mpr
    have hh' : δ≤(shootingK0 b-k z)/b := div_le_div_of_nonneg_right (by linarith [hz.2.2.1]) hb.1.le
    rw [neg_div]
    nlinarith [mul_nonneg (sub_nonneg.mpr hh') ht]
  have hgc (z : ℝ) (hz : z∈Ioo 0 H ∧ shootingN a (k z)<N ∧ k z<khi ∧ z∈Icc (c-1) (c+1) ∧ k z∈Icc (k c-1) (k c+1)) :
      ContinuousOn (g z) (Ici 0) ∧ ContinuousOn (h z) (Ici 0) := by
    have hEc : ContinuousOn (E z) (Ici 0) := fun t ht=>((hdata z hz.1).2.2.2.1 t ht).continuousAt.continuousWithinAt
    exact ⟨hEc.mul (hfieldC z hz).2.1,hEc.mul (hfieldC z hz).2.2⟩
  have hgB (z : ℝ) (hz : z∈Ioo 0 H ∧ shootingN a (k z)<N ∧ k z<khi ∧ z∈Icc (c-1) (c+1) ∧ k z∈Icc (k c-1) (k c+1)) (t : ℝ) (ht : 0≤t) :
      |g z t|≤C*Real.exp (-δ*t) ∧ |h z t|≤C*Real.exp (-δ*t) := by
    have he := (hdata z hz.1).2.2.1 t ht
    have hb' := hB (P z t) (hreg z hz t ht)
    constructor
    · unfold g
      rw [abs_mul,abs_of_pos he,mul_comm]
      exact mul_le_mul hb'.2.1 (hEbound z hz t ht) he.le hC
    · unfold h
      rw [abs_mul,abs_of_pos he,mul_comm]
      exact mul_le_mul hb'.2.2 (hEbound z hz t ht) he.le hC
  have hgP (t : ℝ) (ht : 0≤t) : ContinuousAt (fun z=>g z t) c :=
    (hEpoint t ht).mul ((show Tendsto (costIkField b H η) (𝓝 (P c t)) (𝓝 (costIkField b H η (P c t))) from (hfieldAt t ht).2.1).comp (hpoint t ht).tendsto)
  have hhP (t : ℝ) (ht : 0≤t) : ContinuousAt (fun z=>h z t) c :=
    (hEpoint t ht).mul ((show Tendsto (costIcField b η) (𝓝 (P c t)) (𝓝 (costIcField b η (P c t))) from (hfieldAt t ht).2.2).comp (hpoint t ht).tendsto)
  have hgL (z : ℝ) (hz : z∈Ioo 0 H) : Tendsto (fun t=>∫ u in 0..t,g z u) atTop (𝓝 (Ik z)) := by
    have hh := (hdata z hz).2.2.2.2.2.2.1
    apply hh.congr
    intro t
    apply intervalIntegral.integral_congr
    intro u hu
    unfold g costIkField P b H
    ring
  have hhL (z : ℝ) (hz : z∈Ioo 0 H) : Tendsto (fun t=>∫ u in 0..t,h z u) atTop (𝓝 (Ic z)) := by
    have hh := (hdata z hz).2.2.2.2.2.2.2.1
    apply hh.congr
    intro t
    apply intervalIntegral.integral_congr
    intro u hu
    unfold h costIcField P k b
    ring
  have hgInt (z : ℝ) (hz : z∈Ioo 0 H ∧ shootingN a (k z)<N ∧ k z<khi ∧ z∈Icc (c-1) (c+1) ∧ k z∈Icc (k c-1) (k c+1)) (t : ℝ) (ht : 0≤t) : IntervalIntegrable (g z) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (hgc z hz).1.mono Icc_subset_Ici_self
  have hhInt (z : ℝ) (hz : z∈Ioo 0 H ∧ shootingN a (k z)<N ∧ k z<khi ∧ z∈Icc (c-1) (c+1) ∧ k z∈Icc (k c-1) (k c+1)) (t : ℝ) (ht : 0≤t) : IntervalIntegrable (h z) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (hgc z hz).2.mono Icc_subset_Ici_self
  constructor
  · apply exponential_improper_continuous_from_finite g Ik c C δ hC hδ
    · exact ⟨hgInt c hnear0,fun t ht=>(hgB c hnear0 t ht).1,hgL c hvalid⟩
    · filter_upwards [hnear] with z hz
      exact ⟨hgInt z hz,fun t ht=>(hgB z hz t ht).1,hgL z hz.1⟩
    · intro T hT
      apply finite_integral_continuous_of_local_bound g c C T hT
      · filter_upwards [hnear] with z hz
        refine ⟨(hgc z hz).1.mono Icc_subset_Ici_self,?_⟩
        intro t ht
        exact le_trans (hgB z hz t ht.1).1 (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ht.1)))
      · intro t ht; exact (hgP t ht.1).tendsto
  · apply exponential_improper_continuous_from_finite h Ic c C δ hC hδ
    · exact ⟨hhInt c hnear0,fun t ht=>(hgB c hnear0 t ht).2,hhL c hvalid⟩
    · filter_upwards [hnear] with z hz
      exact ⟨hhInt z hz,fun t ht=>(hgB z hz t ht).2,hhL z hz.1⟩
    · intro T hT
      apply finite_integral_continuous_of_local_bound h c C T hT
      · filter_upwards [hnear] with z hz
        refine ⟨(hgc z hz).2.mono Icc_subset_Ici_self,?_⟩
        intro t ht
        exact le_trans (hgB z hz t ht.1).2 (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ht.1)))
      · intro t ht; exact (hhP t ht.1).tendsto

end
end ViramelisIV
#print axioms ViramelisIV.article_critical_cost_data_exists
#print axioms ViramelisIV.critical_cost_integrals_continuous