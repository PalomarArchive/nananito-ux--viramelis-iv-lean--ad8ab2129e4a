module
public import CriticalLowerPeriod

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem active_periodic_from_eventual (x m : ℝ→ℝ) (P T b H c k η : ℝ)
    (hP : 0<P) (_hT : 0≤T) (hcx : Continuous x) (hcm : Continuous m)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hper : ∀ t≥T,x (t+P)=x t ∧ m (t+P)=m t) :
    ∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t := by
  let G:=activePhysicalField b H c k η ∘ clampRect 0 1
  let F:=fun z=>-(G z)
  obtain ⟨K,hLip⟩ := active_physical_field_clipped_lipschitz b H c k η
  have hLip' : LipschitzWith K F := hLip.neg
  have hG (u v : ℝ) (hu : 0<u ∧ u<1) (hv : 0<v ∧ v<1) :
      G (u,v)=activePhysicalField b H c k η (u,v) := by
    simp only [G,Function.comp_apply]
    rw [clampRect_eq 0 1 (u,v) ⟨⟨hu.1.le,hu.2.le⟩,⟨hv.1.le,hv.2.le⟩⟩]
  let x₁:=fun t=>x (T-t+P)
  let m₁:=fun t=>m (T-t+P)
  let x₂:=fun t=>x (T-t)
  let m₂:=fun t=>m (T-t)
  have hc1 : Continuous x₁ := hcx.comp (by fun_prop)
  have hc2 : Continuous m₁ := hcm.comp (by fun_prop)
  have hc3 : Continuous x₂ := hcx.comp (by fun_prop)
  have hc4 : Continuous m₂ := hcm.comp (by fun_prop)
  have h0 : x₁ 0=x₂ 0 ∧ m₁ 0=m₂ 0 := by simpa [x₁,m₁,x₂,m₂] using hper T le_rfl
  have hh := right_lipschitz_ode_unique F K x₁ m₁ x₂ m₂ 0 T hLip' hc1 hc2 hc3 hc4 h0
    (fun s hs=>by
      have hs' : 0≤T-s+P := by linarith [hs.2]
      have hd := (hxd (T-s+P) hs').comp s (((hasDerivAt_id s).const_sub T).add_const P)
      have hd' : HasDerivWithinAt x₁ (-activeXVel b H c (x₁ s) (m₁ s)) (Ioi s) s := by
        convert hd.hasDerivWithinAt (s:=Ioi s) using 1
        · rfl
        · simp [x₁,m₁]
      change HasDerivWithinAt x₁ (-(G (x₁ s,m₁ s)).1) (Ioi s) s
      rw [hG _ _ (hstate (T-s+P) hs').1 (hstate (T-s+P) hs').2]
      exact hd')
    (fun s hs=>by
      have hs' : 0≤T-s+P := by linarith [hs.2]
      have hd := (hmd (T-s+P) hs').comp s (((hasDerivAt_id s).const_sub T).add_const P)
      have hd' : HasDerivWithinAt m₁ (-activeMVel b η k (x₁ s) (m₁ s)) (Ioi s) s := by
        convert hd.hasDerivWithinAt (s:=Ioi s) using 1
        · rfl
        · simp [x₁,m₁]
      change HasDerivWithinAt m₁ (-(G (x₁ s,m₁ s)).2) (Ioi s) s
      rw [hG _ _ (hstate (T-s+P) hs').1 (hstate (T-s+P) hs').2]
      exact hd')
    (fun s hs=>by
      have hs' : 0≤T-s := by linarith [hs.2]
      have hd := (hxd (T-s) hs').comp s ((hasDerivAt_id s).const_sub T)
      have hd' : HasDerivWithinAt x₂ (-activeXVel b H c (x₂ s) (m₂ s)) (Ioi s) s := by
        convert hd.hasDerivWithinAt (s:=Ioi s) using 1
        · rfl
        · simp [x₂,m₂]
      change HasDerivWithinAt x₂ (-(G (x₂ s,m₂ s)).1) (Ioi s) s
      rw [hG _ _ (hstate (T-s) hs').1 (hstate (T-s) hs').2]
      exact hd')
    (fun s hs=>by
      have hs' : 0≤T-s := by linarith [hs.2]
      have hd := (hmd (T-s) hs').comp s ((hasDerivAt_id s).const_sub T)
      have hd' : HasDerivWithinAt m₂ (-activeMVel b η k (x₂ s) (m₂ s)) (Ioi s) s := by
        convert hd.hasDerivWithinAt (s:=Ioi s) using 1
        · rfl
        · simp [x₂,m₂]
      change HasDerivWithinAt m₂ (-(G (x₂ s,m₂ s)).2) (Ioi s) s
      rw [hG _ _ (hstate (T-s) hs').1 (hstate (T-s) hs').2]
      exact hd')
  intro t ht
  by_cases h : T≤t
  · exact hper t h
  · have h' : T-t∈Icc (0:ℝ) T := ⟨by linarith,by linarith⟩
    have hh' := hh (T-t) h'
    have harg : T-(T-t)=t := by ring
    simpa [x₁,m₁,x₂,m₂,harg] using hh'

theorem active_periodic_from_late_return (x m : ℝ→ℝ) (P T b H c k η : ℝ)
    (hP : 0<P) (hT : 0≤T) (hret : x (T+P)=x T ∧ m (T+P)=m T)
    (hcx : Continuous x) (hcm : Continuous m)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    ∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t := by
  let y:=fun t=>x (T+t)
  let n:=fun t=>m (T+t)
  have hy : Continuous y := hcx.comp (by fun_prop)
  have hn : Continuous n := hcm.comp (by fun_prop)
  have hstate' (t : ℝ) (ht : 0≤t) := hstate (T+t) (add_nonneg hT ht)
  have hyd (t : ℝ) (ht : 0≤t) : HasDerivAt y (activeXVel b H c (y t) (n t)) t := by
    have hh := (hxd (T+t) (add_nonneg hT ht)).comp t ((hasDerivAt_id t).const_add T)
    convert hh using 1
    · rfl
    · simp [y,n]
  have hnd (t : ℝ) (ht : 0≤t) : HasDerivAt n (activeMVel b η k (y t) (n t)) t := by
    have hh := (hmd (T+t) (add_nonneg hT ht)).comp t ((hasDerivAt_id t).const_add T)
    convert hh using 1
    · rfl
    · simp [y,n]
  have hh := active_return_implies_periodic y n P b H c k η hP (by simpa [y,n] using hret) hy hn hstate' hyd hnd
  apply active_periodic_from_eventual x m P T b H c k η hP hT hcx hcm hstate hxd hmd
  intro t ht
  have hh' := hh (t-T) (sub_nonneg.mpr ht)
  have h1 : T+(t-T+P)=t+P := by ring
  have h2 : T+(t-T)=t := by ring
  simpa only [y,n,h1,h2] using hh'

end
end ViramelisIV
#print axioms ViramelisIV.active_periodic_from_eventual
#print axioms ViramelisIV.active_periodic_from_late_return