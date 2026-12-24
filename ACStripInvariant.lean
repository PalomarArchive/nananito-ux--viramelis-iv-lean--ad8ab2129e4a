module
public import ACLowerAttracting

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_first_upper_contact_nonpositive (a b c k η s T d : ℝ) (x m B : ℝ→ℝ)
    (hη : 0<η) (hT : s<T) (had : a≤d)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hm : m T=d) (hbefore : ∀ t∈Ico s T,d<m t) :
    activeB b k (x T) d≤0 := by
  by_contra hn
  push Not at hn
  obtain ⟨hxAc,hmAc,hd⟩:=hsol.2 T hT.le
  have hcx : ContinuousOn x (Icc s T) := by simpa only [uIcc_of_le hT.le] using hxAc.continuousOn
  have hcm : ContinuousOn m (Icc s T) := by simpa only [uIcc_of_le hT.le] using hmAc.continuousOn
  let F:=fun t=>activeMVel b η k (x t) (m t)
  have hF : ContinuousOn F (Icc s T) := by unfold F activeMVel M activeB; fun_prop
  have hpos : 0<F T := by
    unfold F activeMVel
    have hh := (hsol.1 T hT.le).2
    exact mul_pos (mul_pos hη (mul_pos hh.1 (sub_pos.mpr hh.2))) (by rwa [hm])
  let δ:=F T/2
  have hδ : 0<δ := div_pos hpos (by norm_num)
  have he : ∀ᶠ u in 𝓝[Icc s T] T,δ<F u := continuousWithinAt_const.eventually_lt (hF T ⟨hT.le,le_rfl⟩) (by unfold δ; linarith)
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhdsWithin_iff.mp he
  let v:=max s (T-ε/2)
  have hvs : s≤v := le_max_left _ _
  have hvT : v<T := max_lt hT (by linarith)
  have hnear (u : ℝ) (hu : u∈Icc v T) : δ<F u := by
    apply hball
    refine ⟨?_,⟨le_trans hvs hu.1,hu.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2)]
    linarith [le_max_right s (T-ε/2),hu.1]
  have hsub : uIcc v T ⊆ uIcc s T := by rw [uIcc_of_le hvT.le,uIcc_of_le hT.le]; exact Icc_subset_Icc_left hvs
  have hAc:=hmAc.mono hsub
  have hneq : ∀ᵐ u : ℝ ∂volume,u≠T := by rw [ae_iff]; simp
  have hder : ∀ᵐ u ∂volume,u∈Icc v T → δ≤deriv m u := by
    filter_upwards [hd,hneq] with u hu hne
    intro hu'
    have hI : u∈Icc s T := ⟨le_trans hvs hu'.1,hu'.2⟩
    obtain ⟨_,hmd,hB⟩:=hu hI
    rw [hmd.deriv,hB.2.1 (lt_of_le_of_lt had (hbefore u ⟨hI.1,lt_of_le_of_ne hu'.2 hne⟩))]
    exact (hnear u hu').le
  have hh:=ac_deriv_lower_bound m v T δ hvT.le hAc hder
  have hmV := hbefore v ⟨hvs,hvT⟩
  linarith [mul_pos hδ (sub_pos.mpr hvT)]

theorem ac_upper_strip_invariant (a b c k η s : ℝ) (x m B : ℝ→ℝ)
    (hab : a<b) (hη : 0<η) (hd : 0<1/2-k*b)
    (hsol : interiorACFilippovAfter a b c k η s x m B) (hstart : b<m s) :
    ∀ t≥s,b<m t := by
  intro T hT
  by_contra hn
  push Not at hn
  have hst : s<T := lt_of_le_of_ne hT (by intro h; linarith [h ▸ hstart,hn])
  obtain ⟨_,hmAc,_⟩:=hsol.2 T hT
  obtain ⟨t,ht,hm,hbefore⟩:=ac_first_wall_contact m s T b hst hmAc hstart hn
  have hB := ac_first_upper_contact_nonpositive a b c k η s t b x m B hη ht.1 hab.le hsol hm hbefore
  unfold activeB at hB
  linarith

theorem ac_first_lower_contact_nonnegative (a b c k η s T d : ℝ) (x m B : ℝ→ℝ)
    (hη : 0<η) (hT : s<T) (had : a<d)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hm : m T=d) (hbefore : ∀ t∈Ico s T,m t<d) :
    0≤activeB b k (x T) d := by
  by_contra hn
  push Not at hn
  obtain ⟨hxAc,hmAc,hd⟩:=hsol.2 T hT.le
  have hcx : ContinuousOn x (Icc s T) := by simpa only [uIcc_of_le hT.le] using hxAc.continuousOn
  have hcm : ContinuousOn m (Icc s T) := by simpa only [uIcc_of_le hT.le] using hmAc.continuousOn
  let F:=fun t=>activeMVel b η k (x t) (m t)
  have hF : ContinuousOn F (Icc s T) := by unfold F activeMVel M activeB; fun_prop
  have hneg : F T<0 := by
    unfold F activeMVel
    have hh := (hsol.1 T hT.le).2
    exact mul_neg_of_pos_of_neg (mul_pos hη (mul_pos hh.1 (sub_pos.mpr hh.2))) (by rwa [hm])
  let δ:=-(F T)/2
  have hδ : 0<δ := div_pos (neg_pos.mpr hneg) (by norm_num)
  have he : ∀ᶠ u in 𝓝[Icc s T] T,F u< -δ := (hF T ⟨hT.le,le_rfl⟩).eventually_lt continuousWithinAt_const (by unfold δ; linarith)
  have hmE : ∀ᶠ u in 𝓝[Icc s T] T,a<m u := continuousWithinAt_const.eventually_lt (hcm T ⟨hT.le,le_rfl⟩) (by rwa [hm])
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhdsWithin_iff.mp (he.and hmE)
  let v:=max s (T-ε/2)
  have hvs : s≤v := le_max_left _ _
  have hvT : v<T := max_lt hT (by linarith)
  have hnear (u : ℝ) (hu : u∈Icc v T) : F u< -δ ∧ a<m u := by
    apply hball
    refine ⟨?_,⟨le_trans hvs hu.1,hu.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2)]
    linarith [le_max_right s (T-ε/2),hu.1]
  have hsub : uIcc v T ⊆ uIcc s T := by rw [uIcc_of_le hvT.le,uIcc_of_le hT.le]; exact Icc_subset_Icc_left hvs
  have hAc:=hmAc.mono hsub
  have hder : ∀ᵐ u ∂volume,u∈Icc v T → deriv m u≤ -δ := by
    filter_upwards [hd] with u hu
    intro hu'
    have hI : u∈Icc s T := ⟨le_trans hvs hu'.1,hu'.2⟩
    obtain ⟨_,hmd,hB⟩:=hu hI
    rw [hmd.deriv,hB.2.1 (hnear u hu').2]
    exact (hnear u hu').1.le
  have hh:=ac_deriv_upper_bound m v T (-δ) hvT.le hAc hder
  have hmV := hbefore v ⟨hvs,hvT⟩
  linarith [mul_pos hδ (sub_pos.mpr hvT)]

theorem ac_lower_strip_invariant (a b c k η s : ℝ) (x m B : ℝ→ℝ)
    (hab : a<b) (hη : 0<η) (hd : 1/2-k*b<0)
    (hsol : interiorACFilippovAfter a b c k η s x m B) (hstart : m s<b) :
    ∀ t≥s,m t<b := by
  intro T hT
  by_contra hn
  push Not at hn
  have hst : s<T := lt_of_le_of_ne hT (by intro h; linarith [h ▸ hstart,hn])
  obtain ⟨_,hmAc,_⟩:=hsol.2 T hT
  obtain ⟨t,ht,hm,hbefore⟩:=ac_first_wall_contact (fun u=>-m u) s T (-b) hst hmAc.fun_neg (by linarith) (by linarith)
  have hm' : m t=b := by linarith
  have hbefore' : ∀ u∈Ico s t,m u<b := fun u hu=>by have hh:=hbefore u hu; linarith
  have hB := ac_first_lower_contact_nonnegative a b c k η s t b x m B hη ht.1 hab hsol hm' hbefore'
  unfold activeB at hB
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.ac_first_upper_contact_nonpositive
#print axioms ViramelisIV.ac_upper_strip_invariant
#print axioms ViramelisIV.ac_first_lower_contact_nonnegative
#print axioms ViramelisIV.ac_lower_strip_invariant
