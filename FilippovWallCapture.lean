module
public import SlidingCycleLipschitz
public import InactiveEntry

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem finite_right_no_reentry_below (f v : ℝ→ℝ) (s T b : ℝ)
    (hc : Continuous f) (hstart : b≤f s)
    (hd : ∀ t∈Icc s T,HasDerivWithinAt f (v t) (Ioi t) t)
    (hv : ∀ t∈Icc s T,f t<b → 0≤v t) :
    ∀ t∈Icc s T,b≤f t := by
  intro t ht
  by_contra hn
  push Not at hn
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' ht.1 hc.continuousOn (show b∈Icc (f t) (f s) from ⟨hn.le,hstart⟩)
  let S:= Icc s t ∩ f ⁻¹' ({b}:Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨u,hu⟩ := hcS.exists_isGreatest (show S.Nonempty from ⟨z,⟨hz,hz'⟩⟩)
  have hus : s≤u := hu.1.1.1
  have hut : u≤t := hu.1.1.2
  have hfu : f u=b := hu.1.2
  have hbetween : ∀ v∈Ioo u t,f v<b := by
    intro w hw
    by_contra hh
    push Not at hh
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hw.2.le hc.continuousOn
      (show b∈Icc (f t) (f w) from ⟨hn.le,hh⟩)
    have hyS : y∈S := ⟨⟨le_trans hus (le_trans hw.1.le hy.1),hy.2⟩,hy'⟩
    linarith [hu.2 hyS,hy.1,hw.1]
  have h := right_deriv_lower_bound f v u t 0 hut hc.continuousOn
    (fun z hz=>hd z ⟨le_trans hus hz.1.le,le_trans hz.2.le ht.2⟩)
    (fun z hz=>hv z ⟨le_trans hus hz.1.le,le_trans hz.2.le ht.2⟩ (hbetween z hz))
  linarith

theorem finite_attracting_wall_sticks (m v : ℝ→ℝ) (s T a : ℝ)
    (hcm : Continuous m) (hstart : m s=a)
    (hmd : ∀ t∈Icc s T,HasDerivWithinAt m (v t) (Ioi t) t)
    (hbelow : ∀ t∈Icc s T,m t<a → 0≤v t)
    (habove : ∀ t∈Icc s T,a<m t → v t≤0) :
    ∀ t∈Icc s T,m t=a := by
  have hlo := finite_right_no_reentry_below m v s T a hcm hstart.ge hmd hbelow
  have hhi := finite_right_no_reentry_below (fun t=>-m t) (fun t=>-v t) s T (-a) hcm.neg
    (by rw [hstart]) (fun t ht=>(hmd t ht).neg) (fun t ht hm=>neg_nonneg.mpr (habove t ht (by linarith)))
  intro t ht
  exact le_antisymm (by linarith [hhi t ht]) (hlo t ht)

theorem filippov_wall_local_sticking (x m B : ℝ→ℝ) (s a b k η : ℝ)
    (_ha : 0<a ∧ a<1) (hη : 0<η) (hcx : Continuous x) (hcm : Continuous m)
    (hm : m s=a) (hA : activeB b k (x s) a < 0) (hI : 0 < inactiveB k a)
    (hstate : ∀ t≥s,0<m t ∧ m t<1)
    (hmd : ∀ t≥s,HasDerivWithinAt m (η*M (m t)*B t) (Ioi t) t)
    (hB : ∀ t≥s,fullFilippovNormal a b k (x t) (m t) (B t)) :
    ∃ T>s,∀ t∈Icc s T,m t=a := by
  have hAc : Continuous (fun t=>activeB b k (x t) (m t)) := by unfold activeB; fun_prop
  have hIc : Continuous (fun t=>inactiveB k (m t)) := by unfold inactiveB; fun_prop
  have hAe : ∀ᶠ t in 𝓝 s,activeB b k (x t) (m t)<0 := hAc.continuousAt.eventually_lt continuousAt_const (by rw [hm]; exact hA)
  have hIe : ∀ᶠ t in 𝓝 s,0 < inactiveB k (m t) := continuousAt_const.eventually_lt hIc.continuousAt (by rw [hm]; exact hI)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hAe.and hIe)
  let T:=s+ε/2
  have hT : s<T := by unfold T; linarith
  refine ⟨T,hT,finite_attracting_wall_sticks m _ s T a hcm hm (fun t ht=>hmd t ht.1) ?_ ?_⟩
  · intro t ht hlt
    have hmem : t∈Metric.ball s ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      unfold T at ht
      linarith [ht.2]
    have hpos := (hball hmem).2
    rw [(hB t ht.1).1 hlt]
    have hst := hstate t ht.1
    unfold M
    exact mul_nonneg (mul_nonneg hη.le (mul_nonneg hst.1.le (sub_nonneg.mpr hst.2.le))) hpos.le
  · intro t ht hlt
    have hmem : t∈Metric.ball s ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      unfold T at ht
      linarith [ht.2]
    have hneg := (hball hmem).1
    rw [(hB t ht.1).2.1 hlt]
    have hst := hstate t ht.1
    unfold M
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hη.le (mul_nonneg hst.1.le (sub_nonneg.mpr hst.2.le))) hneg.le

theorem filippov_sticks_until_tangent (x m B : ℝ→ℝ) (s T a b k η : ℝ)
    (ha : 0<a ∧ a<1) (hη : 0<η) (hcx : Continuous x) (hcm : Continuous m)
    (hm : m s=a) (hI : 0 < inactiveB k a)
    (hA : ∀ t∈Ico s T,activeB b k (x t) a < 0)
    (hstate : ∀ t≥s,0<m t ∧ m t<1)
    (hmd : ∀ t≥s,HasDerivWithinAt m (η*M (m t)*B t) (Ioi t) t)
    (hB : ∀ t≥s,fullFilippovNormal a b k (x t) (m t) (B t)) :
    ∀ t∈Icc s T,m t=a := by
  intro t ht
  by_contra hne
  let S:= Icc s t ∩ m ⁻¹' ({a}:Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hcm)
  have hs : s∈S := ⟨⟨le_rfl,ht.1⟩,hm⟩
  obtain ⟨u,hu⟩ := hcS.exists_isGreatest ⟨s,hs⟩
  have hus : s≤u := hu.1.1.1
  have hut : u<t := lt_of_le_of_ne hu.1.1.2 (by intro h; exact hne (h ▸ hu.1.2))
  have hmu : m u=a := hu.1.2
  obtain ⟨V,hV,hstick⟩ := filippov_wall_local_sticking x m B u a b k η ha hη hcx hcm hmu
    (hA u ⟨hus,lt_of_lt_of_le hut ht.2⟩) hI
    (fun z hz=>hstate z (le_trans hus hz)) (fun z hz=>hmd z (le_trans hus hz)) (fun z hz=>hB z (le_trans hus hz))
  let w:=min V t
  have huw : u<w := lt_min hV hut
  have hwS : w∈S := ⟨⟨le_trans hus huw.le,min_le_right _ _⟩,hstick w ⟨huw.le,min_le_left _ _⟩⟩
  exact (not_lt_of_ge (hu.2 hwS)) huw

end
end ViramelisIV
#print axioms ViramelisIV.finite_right_no_reentry_below
#print axioms ViramelisIV.finite_attracting_wall_sticks
#print axioms ViramelisIV.filippov_wall_local_sticking
#print axioms ViramelisIV.filippov_sticks_until_tangent