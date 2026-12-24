module
public import ActiveInvariance

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem active_upper_equilibrium_limit (x m : ℝ→ℝ) (s b H c η k r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hr : b<r ∧ r<1)
    (hd : 0<1/2-k*b) (hp : 0≤nullcline b k r ∧ nullcline b k r≤1)
    (hf : activeF b H c r=0)
    (hc : Continuous m) (hs : b<m s)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 (nullcline b k r)) ∧ Tendsto m atTop (𝓝 r) := by
  apply active_strip_convergence x m s b H c η k r hb hη ⟨lt_trans hb.1 hr.1,hr.2⟩ hr.1.ne' hp hstate hxd hmd
    (Or.inl ⟨hr.1,hd,active_upper_strip_invariant x m s b η k hb hη hd hc hs hmd⟩)
  intro z _ _
  rw [hf,mul_zero]

theorem active_lower_equilibrium_limit (x m : ℝ→ℝ) (s b H c η k r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hr : 0<r ∧ r<b)
    (hd : 1/2-k*b<0) (hp : 0≤nullcline b k r ∧ nullcline b k r≤1)
    (hf : activeF b H c r=0)
    (hc : Continuous m) (hs : m s<b)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 (nullcline b k r)) ∧ Tendsto m atTop (𝓝 r) := by
  apply active_strip_convergence x m s b H c η k r hb hη ⟨hr.1,lt_trans hr.2 hb.2⟩ hr.2.ne hp hstate hxd hmd
    (Or.inr ⟨hr.2,hd,active_lower_strip_invariant x m s b η k hb hη hd hc hs hmd⟩)
  intro z _ _
  rw [hf,mul_zero]

theorem active_upper_extinction_limit (x m : ℝ→ℝ) (s b H c η k : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hk : 1/2<k)
    (hd : 0<1/2-k*b)
    (hf : activeF b H c (1/(2*k))≤0)
    (hc : Continuous m) (hs : b<m s)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k))) := by
  let r:=1/(2*k)
  have hk2 : 0<2*k := by linarith
  have hr : b<r ∧ r<1 := ⟨(lt_div_iff₀ hk2).mpr (by nlinarith), (div_lt_iff₀ hk2).mpr (by linarith)⟩
  have hp0 : nullcline b k r=0 := by
    unfold r nullcline
    have h : k*(1/(2*k))=1/2 := by field_simp [show k≠0 by linarith]
    rw [h,sub_self,zero_div]
  have h := active_strip_convergence x m s b H c η k r hb hη ⟨lt_trans hb.1 hr.1,hr.2⟩ hr.1.ne'
    (by rw [hp0]; norm_num) hstate hxd hmd
    (Or.inl ⟨hr.1,hd,active_upper_strip_invariant x m s b η k hb hη hd hc hs hmd⟩)
    (by intro z hz _; rw [hp0,sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hz.le hf)
  rw [hp0] at h
  exact h

end
end ViramelisIV
#print axioms ViramelisIV.active_upper_equilibrium_limit
#print axioms ViramelisIV.active_lower_equilibrium_limit
#print axioms ViramelisIV.active_upper_extinction_limit
