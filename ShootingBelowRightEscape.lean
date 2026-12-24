module
public import RobustEscapeSegment
public import FiniteEscapePhysical
public import ACCriticalRegular
public import ACWallToReference
public import ShootingUpperEscape

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem active_smooth_segment_match (x m y n : ℝ→ℝ) (s T b H c k η : ℝ)
    (hcx : Continuous x) (hcm : Continuous m) (hcy : Continuous y) (hcn : Continuous n)
    (hstart : x s=y s ∧ m s=n s)
    (hstate : ∀ t∈Icc s T,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hstate' : ∀ t∈Icc s T,(0<y t ∧ y t<1) ∧ (0<n t ∧ n t<1))
    (hxd : ∀ t∈Icc s T,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t∈Icc s T,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hyd : ∀ t∈Icc s T,HasDerivAt y (activeXVel b H c (y t) (n t)) t)
    (hnd : ∀ t∈Icc s T,HasDerivAt n (activeMVel b η k (y t) (n t)) t) :
    ∀ t∈Icc s T,x t=y t ∧ m t=n t := by
  let F:=activePhysicalField b H c k η ∘ clampRect 0 1
  obtain ⟨K,hLip⟩:=active_physical_field_clipped_lipschitz b H c k η
  have hF (u v : ℝ) (hu : 0<u ∧ u<1) (hv : 0<v ∧ v<1) :
      F (u,v)=activePhysicalField b H c k η (u,v) := by
    simp only [F,Function.comp_apply]
    rw [clampRect_eq 0 1 (u,v) ⟨⟨hu.1.le,hu.2.le⟩,⟨hv.1.le,hv.2.le⟩⟩]
  apply right_lipschitz_ode_unique F K x m y n s T hLip hcx hcm hcy hcn hstart
  · intro t ht
    have hh := hstate t ⟨ht.1.le,ht.2.le⟩
    rw [hF _ _ hh.1 hh.2]
    exact (hxd t ⟨ht.1.le,ht.2.le⟩).hasDerivWithinAt
  · intro t ht
    have hh := hstate t ⟨ht.1.le,ht.2.le⟩
    rw [hF _ _ hh.1 hh.2]
    exact (hmd t ⟨ht.1.le,ht.2.le⟩).hasDerivWithinAt
  · intro t ht
    have hh := hstate' t ⟨ht.1.le,ht.2.le⟩
    rw [hF _ _ hh.1 hh.2]
    exact (hyd t ⟨ht.1.le,ht.2.le⟩).hasDerivWithinAt
  · intro t ht
    have hh := hstate' t ⟨ht.1.le,ht.2.le⟩
    rw [hF _ _ hh.1 hh.2]
    exact (hnd t ⟨ht.1.le,ht.2.le⟩).hasDerivWithinAt

theorem active_after_n_never_below_n (x m : ℝ→ℝ) (s a b k n η : ℝ)
    (hab : 2*b=1+a) (hb : 0<b ∧ b<1) (hk : k<1) (hn : n=a/(2*(1-k)))
    (hn0 : 0<n ∧ n<b) (hη : 0<η)
    (hstart : m s=n)
    (hcm : Continuous m)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    ∀ t≥s,n≤m t := by
  have hvel (t : ℝ) (ht : s≤t) (hm : m t=n) : 0<activeMVel b η k (x t) (m t) := by
    have h := shooting_exit_threshold a b k hab hk
    rw [←hn] at h
    have hB : 0<activeB b k (x t) n := by
      unfold activeB at h ⊢
      nlinarith [mul_pos (sub_pos.mpr (hstate t ht).1.2) (sub_pos.mpr hn0.2)]
    rw [hm,activeMVel,M]
    exact mul_pos (mul_pos hη (mul_pos hn0.1 (sub_pos.mpr (lt_trans hn0.2 hb.2)))) hB
  intro t ht
  rcases eq_or_lt_of_le ht with he|hl
  · rw [←he,hstart]
  · obtain ⟨u,hu,hu'⟩:=positive_derivative_right_of_zero (fun t=>m t-n) s t _ hl (hvel s le_rfl hstart)
      ((hmd s le_rfl).sub_const n) (by rw [hstart,sub_self])
    have hn' : n<m u := by linarith
    have hh := positive_crossing_impossible m u n hcm hn' (fun v hv he=>⟨activeMVel b η k (x v) (m v),hvel v (le_trans hu.1.le hv) he,hmd v (le_trans hu.1.le hv)⟩) t hu.2.le
    exact hh.le

theorem shooting_below_threshold_right_escape (a b l H c η kstar k : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hab : 2*b=1+a)
    (hH : H=(1-b)^2/2) (hη : 0<η) (hf : activeF b H c l=0)
    (hstar : criticalConnectionAt a b l H c η kstar)
    (hk : shootingDl a l<k ∧ k<kstar) :
    ∃ (Y N C : ℝ→ℝ),interiorFilippovAfter a b c k η 0 Y N C ∧
      Y 0=(1/2-k*a)/(b-a) ∧ N 0=a ∧ ∃ t>0,b<N t := by
  have hk' : k∈Ioo (shootingDl a l) (shootingK0 b) := ⟨hk.1,lt_trans hk.2 hstar.1.2⟩
  obtain ⟨hi,A,N,Z,hkhi,hsthi,hhi,hA,hAa,hnHi,hNb,hZ,hEsc,_⟩ :=
    critical_connection_global_outcomes a b l H c η kstar k hb ha hl hab hη hf hstar hk'
  have geomHi := shooting_parameter_geometry a b l hi ha hl hb.2 hab hhi
  have hlN : l<N := lt_trans geomHi.2.2.2.2.2.1 hnHi
  obtain ⟨T,hT,hcx,hcm,hstart,hmT,hstate,hmin,hxd,hmd⟩ :=
    robust_escape_rescaled_segment Z A N a b l H c η hi k hb ⟨hA,hAa⟩ ha ⟨hlN,hNb⟩ hab hη hf hhi hnHi
      ⟨hk'.1,hkhi⟩ hZ (hEsc hk.2)
  have geom := shooting_parameter_geometry a b l k ha hl hb.2 hab hk'
  have hln : l<shootingN a k := geom.2.2.2.2.2.1
  have hnb : shootingN a k<b := geom.2.2.2.2.2.2.1
  have hFn : shootingF b k (shootingN a k)=1 := geom.2.2.2.2.2.2.2.1
  have hFa : 0<shootingF b k a := lt_trans (by linarith [geom.1]) geom.2.2.2.2.2.2.2.2.1
  obtain ⟨U,xp,mp,hU,hxp,hmp,hstart',hmU,hstate',hmin',hxd',hmd'⟩ :=
    finite_escape_in_physical_time (fun t=>(Z k t).1) (fun t=>(Z k t).2) a b (shootingN a k) H c k η T
      hb ⟨ha.1,lt_trans ha.2 hln⟩ hnb hη hk'.2 hFn hFa hT hcx hcm hstart hmT hstate hmin hxd hmd
  obtain ⟨y,n,hy,hn,hst,hyd,hnd,hcy,hcn⟩:=active_global_interior_exists b H c η k (shootingF b k a) a
    ⟨hFa,geom.2.2.2.2.2.2.2.2.2⟩ ⟨ha.1,lt_trans ha.2 (lt_trans hl hb.2)⟩
  have hmatch := active_smooth_segment_match y n xp mp 0 U b H c k η hcy hcn hxp hmp
    ⟨hy.trans hstart'.2.symm,hn.trans hstart'.1.symm⟩ (fun t ht=>hst t ht.1)
    (fun t ht=>⟨(hstate' t ht).1,lt_of_lt_of_le ha.1 (hstate' t ht).2.1,lt_trans (lt_of_le_of_lt (hstate' t ht).2.2 hnb) hb.2⟩)
    (fun t ht=>hyd t ht.1) (fun t ht=>hnd t ht.1) hxd' hmd'
  have hnU : n U=shootingN a k := (hmatch U ⟨hU.le,le_rfl⟩).2.trans hmU
  have hbound := active_after_n_never_below_n y n U a b k (shootingN a k) η hab hb geom.2.2.2.1 rfl
    ⟨lt_trans ha.1 (lt_trans ha.2 hln),hnb⟩ hη hnU hcn (fun t ht=>hst t (le_trans hU.le ht)) (fun t ht=>hnd t (le_trans hU.le ht))
  have hmA : ∀ t≥0,a≤n t := by
    intro t ht
    rcases le_or_gt U t with h|h
    · exact le_trans (lt_trans ha.2 hln).le (hbound t h)
    · rw [(hmatch t ⟨ht,h.le⟩).2]
      exact (hstate' t ⟨ht,h.le⟩).2.1
  have href := active_above_wall_is_right a b H c k η 0 y n (lt_trans ha.2 hl) hab hH hcy hcn
    (fun t ht=>⟨(hst t ht).1,(hst t ht).2,hmA t ht⟩) hyd hnd
  obtain ⟨t,ht,ht'⟩:=shooting_upper_exit_escapes y n U a b k (shootingN a k) η hab hb geom.2.2.2.1 rfl
    ⟨lt_trans ha.1 (lt_trans ha.2 hln),hnb⟩ hη hnU hcn
    (fun t ht=>hst t (le_trans hU.le ht)) (fun t ht=>hnd t (le_trans hU.le ht))
  exact ⟨y,n,fun t=>activeB b k (y t) (n t),href,hy.trans (shootingF_at_tangent a b k hb.1 (lt_trans ha.2 hl)),hn,t,lt_trans hU ht,ht'⟩

end
end ViramelisIV
#print axioms ViramelisIV.active_smooth_segment_match
#print axioms ViramelisIV.active_after_n_never_below_n
#print axioms ViramelisIV.shooting_below_threshold_right_escape
