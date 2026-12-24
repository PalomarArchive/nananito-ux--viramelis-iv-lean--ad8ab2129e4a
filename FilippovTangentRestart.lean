module
public import FilippovActiveUnique
public import ShootingAboveCycle

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem tangent_cycle_exact_return (y n x m B : ℝ→ℝ) (s U a b H c k η : ℝ)
    (hU : 0<U) (ha : 0<a ∧ a<1) (hab : a<b) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hη : 0<η) (hc : 0<c) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hcy : Continuous y) (hcn : Continuous n) (hcx : Continuous x) (hcm : Continuous m)
    (hstart : y 0=(1/2-k*a)/(b-a) ∧ n 0=a)
    (hret : n U=a ∧ (1/2-k*a)/(b-a)<y U)
    (hm : m s=a) (hx : x s=(1/2-k*a)/(b-a))
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivWithinAt x (X (x t)*fullF a c (m t)) (Ioi t) t)
    (hmd : ∀ t≥s,HasDerivWithinAt m (η*M (m t)*B t) (Ioi t) t)
    (hB : ∀ t≥s,fullFilippovNormal a b k (x t) (m t) (B t))
    (hstate' : ∀ t∈Icc 0 U,(0<y t ∧ y t<1) ∧ (0<n t ∧ n t<1))
    (hactive : ∀ t∈Ioo 0 U,a<n t)
    (hyd : ∀ t∈Icc 0 U,HasDerivAt y (activeXVel b H c (y t) (n t)) t)
    (hnd : ∀ t∈Icc 0 U,HasDerivAt n (activeMVel b η k (y t) (n t)) t) :
    let P:=U+(logit (y U)-logit ((1/2-k*a)/(b-a)))/c
    0<P ∧ m (s+P)=a ∧ x (s+P)=(1/2-k*a)/(b-a) ∧
      (∀ t∈Icc s (s+U),x t=y (t-s) ∧ m t=n (t-s)) ∧
      (∀ t∈Icc (s+U) (s+P),m t=a ∧ logit (x t)=logit (y U)-c*(t-(s+U))) := by
  let ys:=fun t=>y (t-s)
  let ns:=fun t=>n (t-s)
  have hyc : Continuous ys := hcy.comp (by fun_prop)
  have hnc : Continuous ns := hcn.comp (by fun_prop)
  have hsy : x s=ys s ∧ m s=ns s := by simp [ys,ns,hx,hm,hstart.1,hstart.2]
  have hgood (t : ℝ) (ht : t∈Icc s (s+U)) : t-s∈Icc (0:ℝ) U := ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  have hmatch := active_segment_unique_from_tangent x m B ys ns s (s+U) a b H c k η (by linarith) ha hab hab2 hH hη hc hk hI
    hcx hcm hyc hnc hm hx hsy hstate hxd hmd hB
    (fun t ht=>hstate' (t-s) (hgood t ht))
    (fun t ht=>hactive (t-s) ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩)
    (fun t ht=>by
      have hh := (hyd (t-s) (hgood t ⟨ht.1.le,ht.2.le⟩)).comp t ((hasDerivAt_id t).sub_const s)
      convert hh.hasDerivWithinAt (s:=Ioi t) using 1
      · rfl
      · simp [ys,ns])
    (fun t ht=>by
      have hh := (hnd (t-s) (hgood t ⟨ht.1.le,ht.2.le⟩)).comp t ((hasDerivAt_id t).sub_const s)
      convert hh.hasDerivWithinAt (s:=Ioi t) using 1
      · rfl
      · simp [ys,ns])
  have he := hmatch (s+U) ⟨by linarith,le_rfl⟩
  have harg : s+U-s=U := by ring
  dsimp [ys,ns] at he
  rw [harg] at he
  obtain ⟨V,hV,hxV,hwall,htime⟩ := filippov_wall_reaches_tangent x m B (s+U) a b k c η ha hab hη hc hI hcx hcm
    (he.2.trans hret.1)
    (fun t ht=>hstate t (by linarith)) (fun t ht=>hxd t (by linarith))
    (fun t ht=>hmd t (by linarith)) (fun t ht=>hB t (by linarith)) (by rw [he.1]; exact hret.2)
  rw [he.1] at htime
  let P:=U+(logit (y U)-logit ((1/2-k*a)/(b-a)))/c
  have hVP : V=s+P := by unfold P; linarith
  have hP : 0<P := by linarith
  change 0<P ∧ m (s+P)=a ∧ x (s+P)=(1/2-k*a)/(b-a) ∧ _ ∧ _
  refine ⟨hP,by rw [←hVP]; exact hwall V ⟨hV.le,le_rfl⟩,by rwa [←hVP],hmatch,?_⟩
  intro t ht
  have htv : t≤V := by rw [hVP]; exact ht.2
  have hh := filippov_logit_on_wall x m (s+U) t a c ht.1 hcx
    (fun u hu=>(hstate u (by linarith)).1) (fun u hu=>hxd u (by linarith))
    (fun u hu=>hwall u ⟨hu.1,le_trans hu.2 htv⟩)
  rw [he.1] at hh
  exact ⟨hwall t ⟨ht.1,htv⟩,by linarith⟩

end
end ViramelisIV
#print axioms ViramelisIV.tangent_cycle_exact_return