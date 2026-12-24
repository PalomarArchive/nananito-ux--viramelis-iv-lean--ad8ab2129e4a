module
public import ActiveSegmentNear

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem near_active_phase_eventual_periodicity (a b H c k η U s : ℝ) (y n : ℝ→ℝ)
    (hs : s∈Ioo 0 U) (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1) (hab : a<b)
    (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hη : 0<η) (hc : 0<c) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hseg : returningActiveSegment a b H c k η U y n) :
    ∃ r>0,∀ (x m B : ℝ→ℝ),
      interiorFilippovAfter a b c k η s x m B →
      |x s-y s|<r → |m s-n s|<r →
      ∃ T>s, m T=a ∧ x T=(1/2-k*a)/(b-a) ∧
        ∀ t≥T,x (t+segmentPeriod a b c k U y)=x t ∧ m (t+segmentPeriod a b c k U y)=m t := by
  obtain ⟨R,hR,hcap⟩:=near_return_eventual_periodicity a b H c k η U y n ha hb hab hab2 hH hη hc hk hI hseg
  obtain ⟨hU,hcy,hcn,hstart,hret,hstate',hact,hyd,hnd⟩ := hseg
  have hnear : ∀ᶠ t in 𝓝 U,|y t-y U|<R/2 ∧ |n t-a|<R/2 := by
    have e1 := (Metric.tendsto_nhds.mp (hcy.continuousAt (x:=U)).tendsto) (R/2) (by linarith : 0<R/2)
    have e2 := (Metric.tendsto_nhds.mp (hcn.continuousAt (x:=U)).tendsto) (R/2) (by linarith : 0<R/2)
    filter_upwards [e1,e2] with t ht ht'
    rw [Real.dist_eq] at ht ht'
    rw [hret.1] at ht'
    exact ⟨ht,ht'⟩
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp hnear
  obtain ⟨v,hv,hvU⟩:=exists_between (max_lt hs.2 (show U-ε<U by linarith))
  have hsv : s<v := lt_of_le_of_lt (le_max_left _ _) hv
  have hvB : v∈Metric.ball U ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hvU)]
    linarith [le_max_right s (U-ε)]
  obtain ⟨hyv,hnv⟩:=hball hvB
  obtain ⟨u,hu,huMin⟩ := isCompact_Icc.exists_isMinOn (show (Icc s v).Nonempty from ⟨s,le_rfl,hsv.le⟩) hcn.continuousOn
  have hun : a<n u := hact u ⟨lt_of_lt_of_le hs.1 hu.1,lt_of_le_of_lt hu.2 hvU⟩
  let ρ:=min (n u-a) (R/2)
  have hρ : 0<ρ := lt_min (sub_pos.mpr hun) (by linarith)
  have hρR : ρ≤R/2 := min_le_right _ _
  have hmargin (t : ℝ) (ht : t∈Icc s v) : a+ρ≤n t := by
    have h : n u≤n t := huMin ht
    have h' : ρ≤n u-a := min_le_left _ _
    linarith [h]
  obtain ⟨r,hr,hclose⟩ := active_segment_near a b H c k η s v ρ y n hsv hρ hab2 hH hcy hcn
    (fun t ht=>hstate' t ⟨le_trans hs.1.le ht.1,le_trans ht.2 hvU.le⟩) hmargin
    (fun t ht=>(hyd t ⟨le_trans hs.1.le ht.1.le,le_trans ht.2.le hvU.le⟩).hasDerivWithinAt)
    (fun t ht=>(hnd t ⟨le_trans hs.1.le ht.1.le,le_trans ht.2.le hvU.le⟩).hasDerivWithinAt)
  refine ⟨r,hr,?_⟩
  intro x m B hsol hx hm
  obtain ⟨hxv,hmv,_⟩ := hclose x m B hsol hx hm v ⟨hsv.le,le_rfl⟩
  have hxr : |x v-y U|<R := by linarith [abs_sub_le (x v) (y v) (y U)]
  have hmr : |m v-a|<R := by linarith [abs_sub_le (m v) (n v) a]
  obtain ⟨T,hT,hTrest⟩ := hcap x m B v (interior_filippov_after_mono a b c k η s v x m B hsol hsv.le) hxr hmr
  exact ⟨T,lt_trans hsv hT,hTrest⟩

theorem near_sliding_phase_eventual_periodicity (a b H c k η U z : ℝ) (y n : ℝ→ℝ)
    (hz : (1/2-k*a)/(b-a)<z) (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1) (hab : a<b)
    (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hη : 0<η) (hc : 0<c) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hseg : returningActiveSegment a b H c k η U y n) :
    ∃ r>0,∀ (x m B : ℝ→ℝ) (s : ℝ),
      interiorFilippovAfter a b c k η s x m B →
      |x s-z|<r → |m s-a|<r →
      ∃ T>s, m T=a ∧ x T=(1/2-k*a)/(b-a) ∧
        ∀ t≥T,x (t+segmentPeriod a b c k U y)=x t ∧ m (t+segmentPeriod a b c k U y)=m t := by
  have hA : activeB b k z a < 0 := by
    have hh := (div_lt_iff₀ (sub_pos.mpr hab)).mp hz
    unfold activeB
    linarith
  obtain ⟨r,hr,hcap⟩ := local_capture_to_tangent a b c k η z ha hb hab hη hc hA hI
  refine ⟨r,hr,?_⟩
  intro x m B s hsol hx hm
  obtain ⟨T,hT,hmT,hxT⟩ := hcap x m B s hsol.1 hsol.2.1 hsol.2.2.1 hsol.2.2.2.1 hsol.2.2.2.2.1
    hsol.2.2.2.2.2 hx hm
  have hsolT := interior_filippov_after_mono a b c k η s T x m B hsol hT.le
  exact ⟨T,hT,hmT,hxT,segment_path_periodic a b H c k η U T y n x m B ha hab hab2 hH hη hc hk hI hseg hsolT hmT hxT⟩

end
end ViramelisIV
#print axioms ViramelisIV.near_active_phase_eventual_periodicity
#print axioms ViramelisIV.near_sliding_phase_eventual_periodicity
