module
public import StripEnergySigned
public import DynamicsStrip

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem no_nonconstant_periodic_in_smooth_strip (x m : ℝ→ℝ) (P b H c k η r : ℝ)
    (hP : 0<P) (hb : 0<b ∧ b<1) (hη : 0<η) (hf : activeF b H c r=0)
    (hneq : 1/2-k*b≠0)
    (hstate : ∀ t,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hstrip : ∀ t,(b<m t ∧ b<r) ∨ (m t<b ∧ r<b))
    (hxd : ∀ t,HasDerivAt x (X (x t)*activeF b H c (m t)) t)
    (hmd : ∀ t,HasDerivAt m (η*M (m t)*activeB b k (x t) (m t)) t)
    (hxp : ∀ t,x (t+P)=x t) (hmp : ∀ t,m (t+P)=m t) :
    ∀ t,x t=nullcline b k r ∧ m t=r := by
  let E:=fun t=> (-(1/2-k*b)*(r-b))*activeEnergy b r (nullcline b k r) η (x t) (m t)
  let v:=fun t=> (-(1/2-k*b)*(r-b))*((nullcline b k (m t)-nullcline b k r)*(activeF b H c (m t)-activeF b H c r))
  have hd (t : ℝ) : HasDerivAt E (v t) t := by
    have hne : m t≠b := by rcases hstrip t with h|h <;> linarith [h.1]
    have h:=active_energy_derivative x m t b H c k η (nullcline b k r) r hb hη (hstate t).1 (hstate t).2 hne (hxd t) (hmd t)
    rw [hf,mul_zero,zero_add] at h
    simpa [E,v,hf] using h.const_mul (-(1/2-k*b)*(r-b))
  have hnon (t : ℝ) : 0≤v t := strip_energy_scaled_nonnegative b H c k (m t) r (hstrip t)
  have hcE : Continuous E := continuous_iff_continuousAt.mpr fun t=>(hd t).continuousAt
  have hmono : Monotone E := by
    intro s t hst
    rcases eq_or_lt_of_le hst with h|h
    · simp [h]
    · have h' := derivative_nonpositive_endpoint (fun u=> -E u) (fun u=> -v u) s t h hcE.neg.continuousOn
        (fun u _=>(hd u).neg) (fun u _=>neg_nonpos.mpr (hnon u))
      linarith
  have hper (t : ℝ) : E (t+P)=E t := by unfold E; rw [hxp,hmp]
  have hconst (t : ℝ) : E =ᶠ[𝓝 t] (fun _=>E t) := by
    filter_upwards [Ioo_mem_nhds (show t-P<t by linarith) (show t<t+P by linarith)] with u hu
    have h1:=hmono hu.1.le
    have h2:=hmono hu.2.le
    have hh := hper (t-P)
    rw [show t-P+P=t by ring] at hh
    rw [hh.symm] at h1
    rw [hper t] at h2
    exact le_antisymm h2 h1
  have hm (t : ℝ) : m t=r := by
    have hzero : HasDerivAt E 0 t := (hasDerivAt_const t (E t)).congr_of_eventuallyEq (hconst t)
    have h' := (hd t).unique hzero
    by_contra hn
    have hv := strip_energy_scaled_positive b H c k (m t) r (hstrip t) hneq hn
    exact (ne_of_gt hv) h'
  intro t
  have hmd0 : HasDerivAt m 0 t := by
    have he : m=(fun _=>r) := funext hm
    rw [he]
    exact hasDerivAt_const t r
  have hM := (hmd t).unique hmd0
  rw [hm t] at hM
  have hr := (hstate t).2
  rw [hm t] at hr
  have hηM : 0<η*M r := mul_pos hη (mul_pos hr.1 (sub_pos.mpr hr.2))
  change η*M r*activeB b k (x t) r=0 at hM
  have hB : activeB b k (x t) r=0 := (mul_eq_zero.mp hM).resolve_left hηM.ne'
  have hrb : r≠b := by rcases hstrip t with h|h <;> linarith [h.2]
  refine ⟨?_,hm t⟩
  unfold nullcline activeB at *
  apply (eq_div_iff (sub_ne_zero.mpr hrb)).mpr
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.no_nonconstant_periodic_in_smooth_strip
