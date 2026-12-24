module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import RightActiveSmooth
public import CriticalLowerHighContact

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem active_segment_unique_from_interior (x m B y n : ℝ→ℝ) (s T a b H c k η : ℝ)
    (hst : s<T) (hab : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hsol : interiorFilippovAfter a b c k η s x m B)
    (hcy : Continuous y) (hcn : Continuous n)
    (hstart : x s=y s ∧ m s=n s)
    (hstate' : ∀ t∈Icc s T,(0<y t ∧ y t<1) ∧ (0<n t ∧ n t<1))
    (hactive : ∀ t∈Ico s T,a < n t)
    (hyd : ∀ t∈Ioo s T,HasDerivWithinAt y (activeXVel b H c (y t) (n t)) (Ioi t) t)
    (hnd : ∀ t∈Ioo s T,HasDerivWithinAt n (activeMVel b η k (y t) (n t)) (Ioi t) t) :
    ∀ t∈Icc s T,x t=y t ∧ m t=n t := by
  obtain ⟨hcx,hcm,hstate,hxd,hmd,hB⟩:=hsol
  let F:=activePhysicalField b H c k η ∘ clampRect 0 1
  obtain ⟨K,hLip⟩ := active_physical_field_clipped_lipschitz b H c k η
  have hF (u v : ℝ) (hu : 0<u ∧ u<1) (hv : 0<v ∧ v<1) :
      F (u,v)=activePhysicalField b H c k η (u,v) := by
    simp only [F,Function.comp_apply]
    rw [clampRect_eq 0 1 (u,v) ⟨⟨hu.1.le,hu.2.le⟩,⟨hv.1.le,hv.2.le⟩⟩]
  have hloc : ∀ u∈Ico s T, (x u,m u)=(y u,n u) →
      ∃ V>u,∀ t∈Icc u (min V T),(x t,m t)=(y t,n t) := by
    intro u hu he
    have huEq : x u=y u ∧ m u=n u := Prod.mk.inj he
    have hma : a<m u := by rw [huEq.2]; exact hactive u hu
    have hnear : ∀ᶠ t in 𝓝 u,a<m t := continuousAt_const.eventually_lt hcm.continuousAt hma
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
    let V:=u+ε
    have hV : u<V := by unfold V; linarith
    have hv (t : ℝ) (ht : t∈Ioo u V) : a<m t := by
      apply hball
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      unfold V at ht
      linarith [ht.2]
    refine ⟨V,hV,?_⟩
    have hmatch := right_lipschitz_ode_unique F K x m y n u (min V T) hLip hcx hcm hcy hcn huEq
      (fun t ht=>by
        have hs' := hstate t (le_trans hu.1 ht.1.le)
        rw [hF _ _ hs'.1 hs'.2]
        have hh:=hxd t (le_trans hu.1 ht.1.le)
        rw [fullF_active a b H c (m t) hab hH (hv t ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩).le] at hh
        exact hh)
      (fun t ht=>by
        have hs' := hstate t (le_trans hu.1 ht.1.le)
        rw [hF _ _ hs'.1 hs'.2]
        have hh:=hmd t (le_trans hu.1 ht.1.le)
        rw [(hB t (le_trans hu.1 ht.1.le)).2.1 (hv t ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩)] at hh
        exact hh)
      (fun t ht=>by
        have ht' : t∈Ioo s T := ⟨lt_of_le_of_lt hu.1 ht.1,lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
        have hs' := hstate' t ⟨ht'.1.le,ht'.2.le⟩
        rw [hF _ _ hs'.1 hs'.2]
        exact hyd t ht')
      (fun t ht=>by
        have ht' : t∈Ioo s T := ⟨lt_of_le_of_lt hu.1 ht.1,lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
        have hs' := hstate' t ⟨ht'.1.le,ht'.2.le⟩
        rw [hF _ _ hs'.1 hs'.2]
        exact hnd t ht')
    intro t ht
    exact Prod.ext (hmatch t ht).1 (hmatch t ht).2
  have hh := forward_local_equality_global (fun t=>(x t,m t)) (fun t=>(y t,n t)) s T hst.le
    (hcx.prodMk hcm) (hcy.prodMk hcn) (Prod.ext hstart.1 hstart.2) hloc
  intro t ht
  exact Prod.mk.inj (hh t ht)

theorem critical_lower_high_reference_wall (y n : ℝ→ℝ) (a b r H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<r) (hr : r<b)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0)
    (hstart : a < n 0 ∧ n 0<b ∧ stripPotential b r η a-stripPotential b r η r<activeEnergy b r k η (y 0) (n 0))
    (hstate : ∀ t≥0,(0<y t ∧ y t<1) ∧ (0<n t ∧ n t<1))
    (hyd : ∀ t≥0,HasDerivAt y (activeXVel b H c (y t) (n t)) t)
    (hnd : ∀ t≥0,HasDerivAt n (activeMVel b η k (y t) (n t)) t)
    (hcy : Continuous y) (hcn : Continuous n) :
    ∃ T>0,n T=a ∧ k<y T ∧ ∀ t∈Ico 0 T,a<n t := by
  let V:=activeEnergy b r k η (y 0) (n 0)
  obtain ⟨R,hR,hnR⟩ := critical_active_lower_high_must_contact y n 0 a b r H c k η V hb ha hr hk hη hd hf
    ⟨hstart.2.1,rfl⟩ hstart.2.2 hstate hyd hnd hcy hcn
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' hR hcn.continuousOn (show a∈Icc (n R) (n 0) from ⟨hnR.le,hstart.1.le⟩)
  let S:= Icc (0:ℝ) R ∩ n ⁻¹' ({a}:Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hcn)
  obtain ⟨T,hT⟩ := hcS.exists_isLeast ⟨w,⟨hw,hw'⟩⟩
  have hnT : n T=a := hT.1.2
  have hT0 : 0<T := lt_of_le_of_ne hT.1.1.1 (by intro h; rw [←h] at hnT; linarith [hstart.1])
  have hbefore : ∀ t∈Ico 0 T,a<n t := by
    intro t ht
    by_contra hn
    push Not at hn
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' ht.1 hcn.continuousOn (show a∈Icc (n t) (n 0) from ⟨hn,hstart.1.le⟩)
    have huS : u∈S := ⟨⟨hu.1,le_trans hu.2 (le_trans ht.2.le hT.1.1.2)⟩,hu'⟩
    linarith [hT.2 huS,hu.2,ht.2]
  have hmb : ∀ t≥0,n t<b := by
    intro t ht
    by_contra hn
    push Not at hn
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht hcn.continuousOn (show b∈Icc (n 0) (n t) from ⟨hstart.2.1.le,hn⟩)
    exact (critical_active_center_sides y n 0 b η k hη ⟨hk.1.le,hk.2.le⟩ hd hstate hnd).2 u hu.1 hstart.2.1.ne hu'
  have he := active_critical_energy_constant y n 0 T b H c k η r hb hη hd hf hT0
    (fun u hu=>⟨(hstate u hu.1).1,(hstate u hu.1).2,(hmb u hu.1).ne⟩)
    (fun u hu=>hyd u hu.1) (fun u hu=>hnd u hu.1)
  have hxneq : y T≠k := by
    intro heq
    rw [heq,hnT,activeEnergy,entropy_self_zero,zero_add] at he
    linarith [hstart.2.2]
  have hpos : k<y T := by
    by_contra hn
    push Not at hn
    have hlt : y T<k := lt_of_le_of_ne hn hxneq
    have hVel : 0<activeMVel b η k (y T) (n T) := by
      have hh : activeB b k (y T) (n T)=(n T-b)*(y T-k) := by
        unfold activeB
        linarith [hd]
      unfold activeMVel
      rw [hh]
      exact mul_pos (mul_pos hη (mul_pos (hstate T hT0.le).2.1 (sub_pos.mpr (hstate T hT0.le).2.2)))
        (mul_pos_of_neg_of_neg (sub_neg.mpr (hmb T hT0.le)) (sub_neg.mpr hlt))
    let g:=fun t=>activeMVel b η k (y t) (n t)
    have hg : Continuous g := by unfold g activeMVel M activeB; fun_prop
    have hnear : ∀ᶠ u in 𝓝 T,0<g u := continuousAt_const.eventually_lt hg.continuousAt hVel
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
    let t:=T-min (ε/2) (T/2)
    have ht0 : 0≤t := by unfold t; linarith [min_le_right (ε/2) (T/2)]
    have htT : t<T := by unfold t; exact sub_lt_self _ (lt_min (by positivity) (by positivity))
    have hinc := derivative_positive_endpoint n g t T htT hcn.continuousOn
      (fun u hu=>hnd u (le_trans ht0 hu.1.le)) (fun u hu=>by
        apply hball
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2.le),neg_sub]
        unfold t at hu
        linarith [hu.1,min_le_left (ε/2) (T/2)])
    linarith [hbefore t ⟨ht0,htT⟩,hnT]
  exact ⟨T,hT0,hnT,hpos,hbefore⟩

end
end ViramelisIV
#print axioms ViramelisIV.active_segment_unique_from_interior
#print axioms ViramelisIV.critical_lower_high_reference_wall