module
public import RotatingQuarter

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

def activeVector (b H c η k : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (activeXVel b H c z.1 z.2,activeMVel b η k z.1 z.2)

theorem active_global_interior_exists (b H c η k x0 m0 : ℝ)
    (hx : 0<x0 ∧ x0<1) (hm : 0<m0 ∧ m0<1) :
    ∃ (x m : ℝ→ℝ), x 0=x0 ∧ m 0=m0 ∧
      (∀ t≥0,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1)) ∧
      (∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t) ∧
      Continuous x ∧ Continuous m := by
  let F:=activeVector b H c η k ∘ clampRect 0 1
  have hCD : ContDiff ℝ 1 (activeVector b H c η k) := by unfold activeVector activeXVel activeMVel activeF activeB X M; fun_prop
  obtain ⟨K,L,hLip,hBound⟩ := clampRect_extension (activeVector b H c η k) 0 1 (by norm_num) hCD.contDiffOn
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
  let vx:=fun t=>activeF b H c (cm t)
  let vm:=fun t=>η*activeB b k (cx t) (cm t)
  have hc1 : Continuous cx := (clampReal_lipschitz 0 1).continuous.comp hcx
  have hc2 : Continuous cm := (clampReal_lipschitz 0 1).continuous.comp hcm
  have hcvx : Continuous vx := by unfold vx activeF; fun_prop
  have hcvm : Continuous vm := by unfold vm activeB; fun_prop
  have hxdClip : ∀ t,HasDerivAt x (X (cx t)*vx t) t := by
    intro t
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hzd t)
  have hmdClip : ∀ t,HasDerivAt m (X (cm t)*vm t) t := by
    intro t
    have hh := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hzd t)
    convert hh using 1
    · rfl
    · change X (cm t)*vm t=activeMVel b η k (cx t) (cm t)
      unfold activeMVel X M vm
      ring
  have hxin : ∀ t≥0,0<x t ∧ x t<1 :=
    clipped_logistic_interior x vx 0 (by rw [hx0]; exact hx) hcx hcvx (fun t _=>hxdClip t)
  have hmin : ∀ t≥0,0<m t ∧ m t<1 :=
    clipped_logistic_interior m vm 0 (by rw [hm0]; exact hm) hcm hcvm (fun t _=>hmdClip t)
  refine ⟨x,m,hx0,hm0,fun t ht=>⟨hxin t ht,hmin t ht⟩,?_,?_,hcx,hcm⟩
  · intro t ht
    have hx' := hxin t ht
    have hm' := hmin t ht
    change HasDerivAt x (activeXVel b H c (x t) (m t)) t
    simpa only [cx,vx,cm,clampReal_eq 0 1 (x t) ⟨hx'.1.le,hx'.2.le⟩,clampReal_eq 0 1 (m t) ⟨hm'.1.le,hm'.2.le⟩,activeXVel] using hxdClip t
  · intro t ht
    have hx' := hxin t ht
    have hm' := hmin t ht
    have hh : HasDerivAt m (X (m t)*(η*activeB b k (x t) (m t))) t := by
      simpa only [cm,vm,cx,clampReal_eq 0 1 (x t) ⟨hx'.1.le,hx'.2.le⟩,clampReal_eq 0 1 (m t) ⟨hm'.1.le,hm'.2.le⟩] using hmdClip t
    convert hh using 1
    unfold activeMVel M X
    ring

end
end ViramelisIV
#print axioms ViramelisIV.active_global_interior_exists
