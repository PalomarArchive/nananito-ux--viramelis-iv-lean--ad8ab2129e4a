module
public import ClippedLogistic
public import CriticalTargets

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def perfectVector (η k c : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (perfectXVel c z.1 z.2,perfectMVel η k z.1 z.2)

theorem perfect_global_interior_exists (η k c x0 m0 : ℝ)
    (hx : 0<x0 ∧ x0<1) (hm : 0<m0 ∧ m0<1) :
    ∃ (x m : ℝ→ℝ), x 0=x0 ∧ m 0=m0 ∧
      (∀ t≥0,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1)) ∧
      (∀ t≥0,HasDerivAt x (perfectXVel c (x t) (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (perfectMVel η k (x t) (m t)) t) := by
  let F:=perfectVector η k c ∘ clampRect 0 1
  have hCD : ContDiff ℝ 1 (perfectVector η k c) := by unfold perfectVector perfectXVel perfectMVel activeB X M; fun_prop
  obtain ⟨K,L,hLip,hBound⟩ := clampRect_extension (perfectVector η k c) 0 1 (by norm_num) hCD.contDiffOn
  obtain ⟨z,hz0,hzd⟩ := bounded_lipschitz_ode_global F (x0,m0) K L hLip hBound
  let x:=fun t=>(z t).1
  let m:=fun t=>(z t).2
  have hcz : Continuous z := continuous_iff_continuousAt.mpr fun t=>(hzd t).continuousAt
  have hcx : Continuous x := continuous_fst.comp hcz
  have hcm : Continuous m := continuous_snd.comp hcz
  have hx0 : x 0=x0 := congrArg Prod.fst hz0
  have hm0 : m 0=m0 := congrArg Prod.snd hz0
  let cx:=fun t=>clampReal 0 1 (x t)
  let cm:=fun t=>clampReal 0 1 (m t)
  let vx:=fun t=>cm t*(1-cm t)/2-c
  let vm:=fun t=>η*activeB (1/2) k (cx t) (cm t)
  have hc1 : Continuous cx := (clampReal_lipschitz 0 1).continuous.comp hcx
  have hc2 : Continuous cm := (clampReal_lipschitz 0 1).continuous.comp hcm
  have hcvx : Continuous vx := by unfold vx; fun_prop
  have hcvm : Continuous vm := by unfold vm activeB; fun_prop
  have hxdClip : ∀ t,HasDerivAt x (X (cx t)*vx t) t := by
    intro t
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hzd t)
  have hmdClip : ∀ t,HasDerivAt m (X (cm t)*vm t) t := by
    intro t
    have hh := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hzd t)
    convert hh using 1
    · rfl
    · change X (cm t)*vm t=perfectMVel η k (cx t) (cm t)
      unfold perfectMVel X M vm
      ring
  have hxin : ∀ t≥0,0<x t ∧ x t<1 :=
    clipped_logistic_interior x vx 0 (by rw [hx0]; exact hx) hcx hcvx (fun t _=>hxdClip t)
  have hmin : ∀ t≥0,0<m t ∧ m t<1 :=
    clipped_logistic_interior m vm 0 (by rw [hm0]; exact hm) hcm hcvm (fun t _=>hmdClip t)
  refine ⟨x,m,hx0,hm0,fun t ht=>⟨hxin t ht,hmin t ht⟩,?_,?_⟩
  · intro t ht
    have hx' := hxin t ht
    have hm' := hmin t ht
    change HasDerivAt x (perfectXVel c (x t) (m t)) t
    simpa only [cx,vx,cm,clampReal_eq 0 1 (x t) ⟨hx'.1.le,hx'.2.le⟩,clampReal_eq 0 1 (m t) ⟨hm'.1.le,hm'.2.le⟩,perfectXVel] using hxdClip t
  · intro t ht
    have hx' := hxin t ht
    have hm' := hmin t ht
    have hh : HasDerivAt m (X (m t)*(η*activeB (1/2) k (x t) (m t))) t := by
      simpa only [cm,vm,cx,clampReal_eq 0 1 (x t) ⟨hx'.1.le,hx'.2.le⟩,clampReal_eq 0 1 (m t) ⟨hm'.1.le,hm'.2.le⟩] using hmdClip t
    convert hh using 1
    unfold perfectMVel M X
    ring

theorem perfect_critical_every_target_attained (η c r : ℝ)
    (hη : 0<η) (hc : 0<c ∧ c<1/8) (hr : rootL 1 c<r ∧ r<rootU 1 c) :
    ∃ (x m : ℝ→ℝ),
      (∀ t≥0,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1)) ∧
      (∀ t≥0,HasDerivAt x (perfectXVel c (x t) (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (perfectMVel η 1 (x t) (m t)) t) ∧
      Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 r) := by
  obtain ⟨hL,hU,hLf,hUf⟩ := perfect_root_zero_and_order c hc
  rcases lt_trichotomy r (1/2) with h|h|h
  · let m0:=(rootL 1 c+r)/2
    let x0:=criticalInitialX (rootL 1 c) η m0 r
    have hm0 : rootL 1 c<m0 ∧ m0<r := by unfold m0; constructor <;> linarith [hr.1]
    have hx0 := critical_lower_initial_valid (rootL 1 c) η m0 r hη hL hm0 h
    obtain ⟨x,m,hxs,hms,hstate,hxd,hmd⟩ := perfect_global_interior_exists η 1 c x0 m0 hx0
      ⟨lt_trans hL.1 hm0.1,by linarith [hm0.2,h]⟩
    have hh := critical_lower_target_from_initial x m 0 η c r hη hc
      (by rw [hms]; exact ⟨hm0.1,hm0.2,h⟩) (by rw [hxs,hms]) hstate hxd hmd
    exact ⟨x,m,hstate,hxd,hmd,hh⟩
  · obtain ⟨x,m,_hxs,hms,hstate,hxd,hmd⟩ := perfect_global_interior_exists η 1 c (1/2) (1/2)
      (by norm_num) (by norm_num)
    have hh := perfect_critical_x_limit_at_center x m 0 η c hη hc.2 hms hstate hxd hmd
    rw [h]
    exact ⟨x,m,hstate,hxd,hmd,hh⟩
  · let m0:=(rootU 1 c+r)/2
    let x0:=criticalInitialX (rootU 1 c) η m0 r
    have hm0 : r<m0 ∧ m0<rootU 1 c := by unfold m0; constructor <;> linarith [hr.2]
    have hx0 := critical_upper_initial_valid (rootU 1 c) η m0 r hη hU hm0 h
    obtain ⟨x,m,hxs,hms,hstate,hxd,hmd⟩ := perfect_global_interior_exists η 1 c x0 m0 hx0
      ⟨by linarith [h,hm0.1],lt_trans hm0.2 hU.2⟩
    have hh := critical_upper_target_from_initial x m 0 η c r hη hc
      (by rw [hms]; exact ⟨h,hm0.1,hm0.2⟩) (by rw [hxs,hms]) hstate hxd hmd
    exact ⟨x,m,hstate,hxd,hmd,hh⟩

end
end ViramelisIV
#print axioms ViramelisIV.perfect_global_interior_exists
#print axioms ViramelisIV.perfect_critical_every_target_attained
