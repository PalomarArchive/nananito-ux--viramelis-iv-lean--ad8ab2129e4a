module
public import FilippovSegmentMatch

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem segment_all_tangent_returns (a b H c k η U s : ℝ) (y n x m B : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hη : 0<η) (hc : 0<c) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hseg : returningActiveSegment a b H c k η U y n)
    (hsol : interiorFilippovAfter a b c k η s x m B)
    (hm : m s=a) (hx : x s=(1/2-k*a)/(b-a)) :
    ∀ j : ℕ, m (s+j*segmentPeriod a b c k U y)=a ∧ x (s+j*segmentPeriod a b c k U y)=(1/2-k*a)/(b-a) := by
  let P:=segmentPeriod a b c k U y
  have hP : 0<P := lt_trans hseg.1 (segment_period_positive a b H c k η U y n hc hseg)
  intro j
  induction j with
  | zero => simpa using And.intro hm hx
  | succ j ih =>
    let r:=s+(j:ℝ)*P
    have hrs : s≤r := by unfold r; exact le_add_of_nonneg_right (by positivity)
    have hsol' := interior_filippov_after_mono a b c k η s r x m B hsol hrs
    have hret := segment_period_restart a b H c k η U r y n x m B ha hab hab2 hH hη hc hk hI hseg hsol' ih.1 ih.2
    have hr : r+P=s+(↑(j+1):ℝ)*P := by unfold r; push_cast; ring
    change m (s+(↑(j+1):ℝ)*P)=a ∧ x (s+(↑(j+1):ℝ)*P)=(1/2-k*a)/(b-a)
    rw [←hr]
    exact ⟨hret.2.1,hret.2.2.1⟩

theorem segment_all_paths_match (a b H c k η U s r : ℝ) (y n x m B x' m' B' : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hη : 0<η) (hc : 0<c) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hseg : returningActiveSegment a b H c k η U y n)
    (hsol : interiorFilippovAfter a b c k η s x m B)
    (hsol' : interiorFilippovAfter a b c k η r x' m' B')
    (hm : m s=a) (hx : x s=(1/2-k*a)/(b-a))
    (hm' : m' r=a) (hx' : x' r=(1/2-k*a)/(b-a)) :
    ∀ t≥0,x (s+t)=x' (r+t) ∧ m (s+t)=m' (r+t) := by
  let P:=segmentPeriod a b c k U y
  have hP : 0<P := lt_trans hseg.1 (segment_period_positive a b H c k η U y n hc hseg)
  have hret := segment_all_tangent_returns a b H c k η U s y n x m B ha hab hab2 hH hη hc hk hI hseg hsol hm hx
  have hret' := segment_all_tangent_returns a b H c k η U r y n x' m' B' ha hab hab2 hH hη hc hk hI hseg hsol' hm' hx'
  have hind : ∀ j : ℕ,∀ t∈Icc (0:ℝ) (j*P),x (s+t)=x' (r+t) ∧ m (s+t)=m' (r+t) := by
    intro j
    induction j with
    | zero =>
      intro t ht
      have hzero : t=0 := by simp only [Nat.cast_zero,zero_mul] at ht; exact le_antisymm ht.2 ht.1
      subst t
      simpa using And.intro (hx.trans hx'.symm) (hm.trans hm'.symm)
    | succ j ih =>
      intro t ht
      by_cases h : t≤j*P
      · exact ih t ⟨ht.1,h⟩
      · let u:=s+(j:ℝ)*P
        let v:=r+(j:ℝ)*P
        have hus : s≤u := by unfold u; exact le_add_of_nonneg_right (by positivity)
        have hvr : r≤v := by unfold v; exact le_add_of_nonneg_right (by positivity)
        have hsolu := interior_filippov_after_mono a b c k η s u x m B hsol hus
        have hsolv := interior_filippov_after_mono a b c k η r v x' m' B' hsol' hvr
        have ht' : t-j*P∈Icc (0:ℝ) P := by
          refine ⟨sub_nonneg.mpr (le_of_not_ge h),?_⟩
          push_cast at ht
          linarith [ht.2]
        have hh := segment_period_two_paths_match a b H c k η U u v y n x m B x' m' B'
          ha hab hab2 hH hη hc hk hI hseg hsolu hsolv (hret j).1 (hret j).2 (hret' j).1 (hret' j).2 (t-j*P) ht'
        have hu : u+(t-j*P)=s+t := by unfold u; ring
        have hv : v+(t-j*P)=r+t := by unfold v; ring
        rwa [hu,hv] at hh
  intro t ht
  obtain ⟨j,hj⟩ := exists_nat_gt (t/P)
  exact hind j t ⟨ht,((div_lt_iff₀ hP).mp hj).le⟩

theorem segment_path_periodic (a b H c k η U s : ℝ) (y n x m B : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hη : 0<η) (hc : 0<c) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hseg : returningActiveSegment a b H c k η U y n)
    (hsol : interiorFilippovAfter a b c k η s x m B)
    (hm : m s=a) (hx : x s=(1/2-k*a)/(b-a)) :
    ∀ t≥s,x (t+segmentPeriod a b c k U y)=x t ∧ m (t+segmentPeriod a b c k U y)=m t := by
  let P:=segmentPeriod a b c k U y
  have hP : 0<P := lt_trans hseg.1 (segment_period_positive a b H c k η U y n hc hseg)
  have hret := segment_period_restart a b H c k η U s y n x m B ha hab hab2 hH hη hc hk hI hseg hsol hm hx
  have hsol' := interior_filippov_after_mono a b c k η s (s+P) x m B hsol (le_add_of_nonneg_right hP.le)
  intro t ht
  have hh := segment_all_paths_match a b H c k η U (s+P) s y n x m B x m B ha hab hab2 hH hη hc hk hI
    hseg hsol' hsol hret.2.1 hret.2.2.1 hm hx (t-s) (sub_nonneg.mpr ht)
  have h1 : s+P+(t-s)=t+P := by ring
  have h2 : s+(t-s)=t := by ring
  rwa [h1,h2] at hh

end
end ViramelisIV
#print axioms ViramelisIV.segment_all_tangent_returns
#print axioms ViramelisIV.segment_all_paths_match
#print axioms ViramelisIV.segment_path_periodic