module
public import CriticalUpperReturn
public import FilippovActiveUnique

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem active_return_implies_periodic (x m : ℝ→ℝ) (P b H c k η : ℝ)
    (hP : 0<P) (hret : x P=x 0 ∧ m P=m 0)
    (hcx : Continuous x) (hcm : Continuous m)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    ∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t := by
  let F:=activePhysicalField b H c k η ∘ clampRect 0 1
  obtain ⟨K,hLip⟩ := active_physical_field_clipped_lipschitz b H c k η
  let y:=fun t=>x (t+P)
  let n:=fun t=>m (t+P)
  have hy : Continuous y := hcx.comp (by fun_prop)
  have hn : Continuous n := hcm.comp (by fun_prop)
  have hF (u v : ℝ) (hu : 0<u ∧ u<1) (hv : 0<v ∧ v<1) :
      F (u,v)=activePhysicalField b H c k η (u,v) := by
    simp only [F,Function.comp_apply]
    rw [clampRect_eq 0 1 (u,v) ⟨⟨hu.1.le,hu.2.le⟩,⟨hv.1.le,hv.2.le⟩⟩]
  have hstart : y 0=x 0 ∧ n 0=m 0 := by simp [y,n,hret.1,hret.2]
  intro t ht
  have hh := right_lipschitz_ode_unique F K y n x m 0 t hLip hy hn hcx hcm hstart
    (fun s hs=>by
      have hs' : 0≤s+P := by linarith [hs.1]
      rw [hF _ _ (hstate (s+P) hs').1 (hstate (s+P) hs').2]
      have hd := (hxd (s+P) hs').comp s ((hasDerivAt_id s).add_const P)
      convert hd.hasDerivWithinAt (s:=Ioi s) using 1
      · rfl
      · simp [activePhysicalField])
    (fun s hs=>by
      have hs' : 0≤s+P := by linarith [hs.1]
      rw [hF _ _ (hstate (s+P) hs').1 (hstate (s+P) hs').2]
      have hd := (hmd (s+P) hs').comp s ((hasDerivAt_id s).add_const P)
      convert hd.hasDerivWithinAt (s:=Ioi s) using 1
      · rfl
      · simp [activePhysicalField])
    (fun s hs=>by rw [hF _ _ (hstate s hs.1.le).1 (hstate s hs.1.le).2]; exact (hxd s hs.1.le).hasDerivWithinAt)
    (fun s hs=>by rw [hF _ _ (hstate s hs.1.le).1 (hstate s hs.1.le).2]; exact (hmd s hs.1.le).hasDerivWithinAt) t ⟨ht,le_rfl⟩
  exact hh

theorem critical_upper_energy_periodic_exists (V b r H c k η : ℝ)
    (hb : 0<b ∧ b<1) (hr : b<r ∧ r<1) (hV : 0<V)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0) :
    ∃ (P : ℝ) (x m : ℝ→ℝ),0<P ∧
      (∀ t≥0,(0<x t ∧ x t<1) ∧ b<m t ∧ m t<1) ∧
      (∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t) ∧
      (∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t) ∧
      (∀ t≥0,activeEnergy b r k η (x t) (m t)=V) := by
  obtain ⟨z,hz,_⟩ := upper_potential_right_level b r η (V+stripPotential b r η r) hb hr hη (by linarith)
  obtain ⟨x,m,hx,hm,hstate',hxd,hmd,hcx,hcm⟩ := active_global_interior_exists b H c η k k z hk
    ⟨lt_trans hb.1 (lt_trans hr.1 hz.1.1),hz.1.2⟩
  obtain ⟨n,d,hbn,hnr,hpos,hcompact,_⟩ := critical_active_upper_compact x m 0 z b r H c k η hb ⟨hr.1,hz.1⟩ hk hη hd hf ⟨hx,hm⟩ hstate' hxd hmd hcm
  obtain ⟨P,hP,hxP,hmP⟩ := critical_active_upper_returns x m 0 z b r H c k η hb ⟨hr.1,hz.1⟩ hk hη hd hf ⟨hx,hm⟩ hstate' hxd hmd hcx hcm
  have hstate (t : ℝ) (ht : 0≤t) : (0<x t ∧ x t<1) ∧ b<m t ∧ m t<1 :=
    ⟨(hstate' t ht).1,lt_of_lt_of_le hbn (hcompact t ht).1,(hstate' t ht).2.2⟩
  refine ⟨P,x,m,hP,hstate,hxd,hmd,active_return_implies_periodic x m P b H c k η hP ⟨hxP.trans hx.symm,hmP.trans hm.symm⟩ hcx hcm hstate' hxd hmd,?_⟩
  intro t ht
  have hE0 : activeEnergy b r k η (x 0) (m 0)=V := by
    rw [hx,hm,activeEnergy,entropy_self_zero,zero_add,hz.2]
    ring
  rcases eq_or_lt_of_le ht with he|he
  · rwa [←he]
  · have hh := active_critical_energy_constant x m 0 t b H c k η r hb hη hd hf he
      (fun u hu=>⟨(hstate' u hu.1).1,(hstate' u hu.1).2,(hstate u hu.1).2.1.ne'⟩)
      (fun u hu=>hxd u hu.1) (fun u hu=>hmd u hu.1)
    exact hh.trans hE0

end
end ViramelisIV
#print axioms ViramelisIV.active_return_implies_periodic
#print axioms ViramelisIV.critical_upper_energy_periodic_exists