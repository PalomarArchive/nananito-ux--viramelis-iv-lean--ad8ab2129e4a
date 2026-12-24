module
public import CriticalWallFilippovCapture

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def criticalTangentSegment (a b H c k η U : ℝ) (y n : ℝ→ℝ) : Prop :=
  0<U ∧ Continuous y ∧ Continuous n ∧
  (y 0=k ∧ n 0=a) ∧ (y U=k ∧ n U=a) ∧
  (∀ t∈Icc 0 U,(0<y t ∧ y t<1) ∧ (0<n t ∧ n t<1)) ∧
  (∀ t∈Ioo 0 U,a<n t) ∧
  (∀ t∈Icc 0 U,HasDerivAt y (activeXVel b H c (y t) (n t)) t) ∧
  (∀ t∈Icc 0 U,HasDerivAt n (activeMVel b η k (y t) (n t)) t)

theorem critical_tangent_segment_exists (a b r H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<r) (hr : r<b)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0) :
    ∃ (U : ℝ) (y n : ℝ→ℝ),criticalTangentSegment a b H c k η U y n := by
  obtain ⟨y,n,hy,hn,hstate,hyd,hnd,hcy,hcn⟩ :=
    active_global_interior_exists b H c η k k a hk ⟨ha.1,lt_trans ha.2 (lt_trans hr hb.2)⟩
  obtain ⟨z,d,_,hzb,_,hcompact,henergy⟩ := critical_active_lower_compact y n 0 a b r H c k η hb ha hr hk hη hd hf
    ⟨hy,hn⟩ hstate hyd hnd hcn
  obtain ⟨R,hR,hyR,hnR⟩ := critical_active_lower_returns y n 0 a b r H c k η hb ha hr hk hη hd hf
    ⟨hy,hn⟩ hstate hyd hnd hcy hcn
  have hfA : activeF b H c a<0 := by
    unfold activeF at *
    nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0<2*b-a-r by linarith [ha.2,hr])]
  have hdy := hyd 0 le_rfl
  rw [hy,hn] at hdy
  have hneg : activeXVel b H c k a<0 := mul_neg_of_pos_of_neg (mul_pos hk.1 (sub_pos.mpr hk.2)) hfA
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hdy.hasDerivWithinAt (s:=Ioi (0:ℝ)))
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ),y t<k := by
    filter_upwards [(tendsto_order.mp hlim).2 0 hneg,self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field,sub_zero,hy] at ht
    rcases div_neg_iff.mp ht with h|h
    · have hp : 0<t := ht0
      linarith [h.2]
    · linarith [h.1]
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let d0:=min (ε/2) (R/2)
  have hd0 : 0<d0 := lt_min (by positivity) (by positivity)
  have hdR : d0<R := by unfold d0; linarith [min_le_right (ε/2) (R/2)]
  have haway : ∀ t∈Ioc 0 d0,a<n t := by
    intro t ht
    have hlt : y t<k := hball ⟨by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1.le]
      unfold d0 at ht
      linarith [ht.2,min_le_left (ε/2) (R/2)],ht.1⟩
    have hge := (hcompact t ht.1.le).1
    by_contra hn'
    push Not at hn'
    have hEq : n t=a := le_antisymm hn' hge
    have he := henergy t ht.1.le
    rw [hEq] at he
    have hyEq := (critical_wall_tangent_unique a b r k η (y t) hk (hstate t ht.1.le).1).mp he
    linarith
  let S:= Icc d0 R ∩ n ⁻¹' ({a}:Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hcn)
  obtain ⟨U,hU⟩ := hcS.exists_isLeast ⟨R,⟨⟨hdR.le,le_rfl⟩,hnR⟩⟩
  have hnU : n U=a := hU.1.2
  have hU0 : 0<U := lt_of_lt_of_le hd0 hU.1.1.1
  have hyU : y U=k := (critical_wall_tangent_unique a b r k η (y U) hk (hstate U hU0.le).1).mp (by
    have hh := henergy U hU0.le
    rwa [hnU] at hh)
  have hmin : ∀ t∈Ioo 0 U,a<n t := by
    intro t ht
    by_cases h : t≤d0
    · exact haway t ⟨ht.1,h⟩
    · have hge := (hcompact t ht.1.le).1
      by_contra hn'
      push Not at hn'
      have hEq : n t=a := le_antisymm hn' hge
      have htS : t∈S := ⟨⟨(lt_of_not_ge h).le,le_trans ht.2.le hU.1.1.2⟩,hEq⟩
      exact (not_lt_of_ge (hU.2 htS)) ht.2
  exact ⟨U,y,n,hU0,hcy,hcn,⟨hy,hn⟩,⟨hyU,hnU⟩,fun t ht=>hstate t ht.1,hmin,
    fun t ht=>hyd t ht.1,fun t ht=>hnd t ht.1⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_tangent_segment_exists