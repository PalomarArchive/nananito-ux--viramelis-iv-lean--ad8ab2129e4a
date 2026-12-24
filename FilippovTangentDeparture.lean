module
public import FilippovLocalAttraction
public import WallRule

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem filippov_no_reentry_from_wall (x m B : ℝ→ℝ) (s a b k η : ℝ)
    (hη : 0<η) (hk : 0≤k) (hI : 0 < inactiveB k a) (hcm : Continuous m)
    (hm : a≤m s) (hstate : ∀ t≥s,0<m t ∧ m t<1)
    (hmd : ∀ t≥s,HasDerivWithinAt m (η*M (m t)*B t) (Ioi t) t)
    (hB : ∀ t≥s,fullFilippovNormal a b k (x t) (m t) (B t)) :
    ∀ t≥s,a≤m t := by
  apply right_no_reentry_below m (fun t=>η*M (m t)*B t) s a hcm hm hmd
  intro t ht hlt
  rw [(hB t ht).1 hlt]
  have hpos : 0 ≤ inactiveB k (m t) := by
    unfold inactiveB at *
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hlt.le)]
  unfold M
  exact mul_nonneg (mul_nonneg hη.le (mul_nonneg (hstate t ht).1.le (sub_nonneg.mpr (hstate t ht).2.le))) hpos

theorem filippov_tangent_departs_active (x m B : ℝ→ℝ) (s a b H c k η : ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hη : 0<η) (hc : 0<c) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hcx : Continuous x) (hcm : Continuous m)
    (hm : m s=a) (hx : x s=(1/2-k*a)/(b-a))
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivWithinAt x (X (x t)*fullF a c (m t)) (Ioi t) t)
    (hmd : ∀ t≥s,HasDerivWithinAt m (η*M (m t)*B t) (Ioi t) t)
    (hB : ∀ t≥s,fullFilippovNormal a b k (x t) (m t) (B t)) :
    ∃ T>s,∀ t∈Ioo s T,
      HasDerivWithinAt x (activeXVel b H c (x t) (m t)) (Ioi t) t ∧
      HasDerivWithinAt m (activeMVel b η k (x t) (m t)) (Ioi t) t := by
  have hbound := filippov_no_reentry_from_wall x m B s a b k η hη hk hI hcm hm.ge (fun t ht=>(hstate t ht).2) hmd hB
  have hdx := hxd s le_rfl
  rw [hm,fullF_inactive a c a le_rfl] at hdx
  have hneg : X (x s)*(-c)<0 := mul_neg_of_pos_of_neg (mul_pos (hstate s le_rfl).1.1 (sub_pos.mpr (hstate s le_rfl).1.2)) (neg_neg_of_pos hc)
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hdx
  have hnear : ∀ᶠ t in 𝓝[>] s,x t<x s := by
    filter_upwards [(tendsto_order.mp hlim).2 0 hneg,self_mem_nhdsWithin] with t ht hts
    rw [slope_def_field] at ht
    have hts' : s<t := hts
    rcases div_neg_iff.mp ht with h|h
    · linarith [h.1]
    · linarith [h.2]
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  refine ⟨s+ε,by linarith,?_⟩
  intro t ht
  have hlt : x t<x s := hball ⟨by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    linarith [ht.2],ht.1⟩
  have hA : 0 < activeB b k (x t) a := by
    have hh := mul_lt_mul_of_pos_right hlt (sub_pos.mpr hab)
    rw [hx,div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')] at hh
    unfold activeB
    linarith
  have hma := hbound t ht.1.le
  have hBn : B t=activeB b k (x t) (m t) := by
    rcases eq_or_lt_of_le hma with he|hl
    · have hwall := right_wall_rule_from_inclusion x m B s t a b η k ht.1.le ha he.symm hη hcx hcm
        (fun u hu=>hbound u (le_trans ht.1.le hu)) hmd (fun u hu hlt=>(hB u hu).2.1 hlt)
        ((hB t ht.1.le).2.2 he.symm).1
      rcases hwall with h|h
      · exact h
      · rw [←he] at h
        linarith [h.2]
    · exact (hB t ht.1.le).2.1 hl
  constructor
  · have hh := hxd t ht.1.le
    rw [fullF_active a b H c (m t) hab2 hH hma] at hh
    exact hh
  · have hh := hmd t ht.1.le
    rw [hBn] at hh
    exact hh

end
end ViramelisIV
#print axioms ViramelisIV.filippov_no_reentry_from_wall
#print axioms ViramelisIV.filippov_tangent_departs_active