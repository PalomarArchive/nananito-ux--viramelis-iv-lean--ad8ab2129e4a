module
public import FilippovTangentRestart

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

def interiorFilippovAfter (a b c k η s : ℝ) (x m B : ℝ→ℝ) : Prop :=
  Continuous x ∧ Continuous m ∧
  (∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1)) ∧
  (∀ t≥s,HasDerivWithinAt x (X (x t)*fullF a c (m t)) (Ioi t) t) ∧
  (∀ t≥s,HasDerivWithinAt m (η*M (m t)*B t) (Ioi t) t) ∧
  (∀ t≥s,fullFilippovNormal a b k (x t) (m t) (B t))

def returningActiveSegment (a b H c k η U : ℝ) (y n : ℝ→ℝ) : Prop :=
  0<U ∧ Continuous y ∧ Continuous n ∧
  (y 0=(1/2-k*a)/(b-a) ∧ n 0=a) ∧
  (n U=a ∧ (1/2-k*a)/(b-a)<y U) ∧
  (∀ t∈Icc 0 U,(0<y t ∧ y t<1) ∧ (0<n t ∧ n t<1)) ∧
  (∀ t∈Ioo 0 U,a<n t) ∧
  (∀ t∈Icc 0 U,HasDerivAt y (activeXVel b H c (y t) (n t)) t) ∧
  (∀ t∈Icc 0 U,HasDerivAt n (activeMVel b η k (y t) (n t)) t)

def segmentPeriod (a b c k U : ℝ) (y : ℝ→ℝ) : ℝ :=
  U+(logit (y U)-logit ((1/2-k*a)/(b-a)))/c

theorem interior_filippov_after_mono (a b c k η s t : ℝ) (x m B : ℝ→ℝ)
    (h : interiorFilippovAfter a b c k η s x m B) (hst : s≤t) :
    interiorFilippovAfter a b c k η t x m B :=
  ⟨h.1,h.2.1,fun u hu=>h.2.2.1 u (le_trans hst hu),fun u hu=>h.2.2.2.1 u (le_trans hst hu),
    fun u hu=>h.2.2.2.2.1 u (le_trans hst hu),fun u hu=>h.2.2.2.2.2 u (le_trans hst hu)⟩

theorem segment_period_positive (a b H c k η U : ℝ) (y n : ℝ→ℝ)
    (hc : 0<c) (h : returningActiveSegment a b H c k η U y n) :
    U<segmentPeriod a b c k U y := by
  have hL : (1/2-k*a)/(b-a)∈Ioo (0:ℝ) 1 := by rw [←h.2.2.2.1.1]; exact (h.2.2.2.2.2.1 0 ⟨le_rfl,h.1.le⟩).1
  have hR : y U∈Ioo (0:ℝ) 1 := (h.2.2.2.2.2.1 U ⟨h.1.le,le_rfl⟩).1
  have hg := logit_strictMono_unit hL hR h.2.2.2.2.1.2
  unfold segmentPeriod
  linarith [div_pos (sub_pos.mpr hg) hc]

theorem segment_period_restart (a b H c k η U s : ℝ) (y n x m B : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hη : 0<η) (hc : 0<c) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hseg : returningActiveSegment a b H c k η U y n)
    (hsol : interiorFilippovAfter a b c k η s x m B)
    (hm : m s=a) (hx : x s=(1/2-k*a)/(b-a)) :
    let P:=segmentPeriod a b c k U y
    0<P ∧ m (s+P)=a ∧ x (s+P)=(1/2-k*a)/(b-a) ∧
      (∀ t∈Icc s (s+U),x t=y (t-s) ∧ m t=n (t-s)) ∧
      (∀ t∈Icc (s+U) (s+P),m t=a ∧ logit (x t)=logit (y U)-c*(t-(s+U))) := by
  obtain ⟨hU,hcy,hcn,hstart,hret,hstate',hactive,hyd,hnd⟩ := hseg
  obtain ⟨hcx,hcm,hstate,hxd,hmd,hB⟩ := hsol
  exact tangent_cycle_exact_return y n x m B s U a b H c k η hU ha hab hab2 hH hη hc hk hI
    hcy hcn hcx hcm hstart hret hm hx hstate hxd hmd hB hstate' hactive hyd hnd

theorem segment_period_two_paths_match (a b H c k η U s r : ℝ)
    (y n x m B x' m' B' : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hη : 0<η) (hc : 0<c) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hseg : returningActiveSegment a b H c k η U y n)
    (hsol : interiorFilippovAfter a b c k η s x m B)
    (hsol' : interiorFilippovAfter a b c k η r x' m' B')
    (hm : m s=a) (hx : x s=(1/2-k*a)/(b-a))
    (hm' : m' r=a) (hx' : x' r=(1/2-k*a)/(b-a)) :
    ∀ t∈Icc 0 (segmentPeriod a b c k U y),x (s+t)=x' (r+t) ∧ m (s+t)=m' (r+t) := by
  have hret := segment_period_restart a b H c k η U s y n x m B ha hab hab2 hH hη hc hk hI hseg hsol hm hx
  have hret' := segment_period_restart a b H c k η U r y n x' m' B' ha hab hab2 hH hη hc hk hI hseg hsol' hm' hx'
  intro t ht
  by_cases htU : t≤U
  · have h1 := hret.2.2.2.1 (s+t) ⟨by linarith [ht.1],by linarith⟩
    have h2 := hret'.2.2.2.1 (r+t) ⟨by linarith [ht.1],by linarith⟩
    have hs : s+t-s=t := by ring
    have hr : r+t-r=t := by ring
    rw [hs] at h1
    rw [hr] at h2
    exact ⟨h1.1.trans h2.1.symm,h1.2.trans h2.2.symm⟩
  · have htU' := (lt_of_not_ge htU).le
    have h1 := hret.2.2.2.2 (s+t) ⟨by linarith,by linarith [ht.2]⟩
    have h2 := hret'.2.2.2.2 (r+t) ⟨by linarith,by linarith [ht.2]⟩
    have hs : s+t-(s+U)=t-U := by ring
    have hr : r+t-(r+U)=t-U := by ring
    rw [hs] at h1
    rw [hr] at h2
    have hs' := (hsol.2.2.1 (s+t) (by linarith [ht.1])).1
    have hr' := (hsol'.2.2.1 (r+t) (by linarith [ht.1])).1
    exact ⟨logit_strictMono_unit.injOn hs' hr' (h1.2.trans h2.2.symm),h1.1.trans h2.1.symm⟩

end
end ViramelisIV
#print axioms ViramelisIV.interior_filippov_after_mono
#print axioms ViramelisIV.segment_period_positive
#print axioms ViramelisIV.segment_period_restart
#print axioms ViramelisIV.segment_period_two_paths_match