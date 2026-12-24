module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import FilippovTangentDeparture
public import ForwardLocalEquality

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def activePhysicalField (b H c k η : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (activeXVel b H c z.1 z.2,activeMVel b η k z.1 z.2)

theorem active_physical_field_clipped_lipschitz (b H c k η : ℝ) :
    ∃ K : NNReal,LipschitzWith K (activePhysicalField b H c k η ∘ clampRect 0 1) := by
  have hc : ContDiff ℝ 1 (activePhysicalField b H c k η) := by
    unfold activePhysicalField activeXVel activeMVel X M activeF activeB
    fun_prop
  obtain ⟨K,L,hK,_⟩ := clampRect_extension (activePhysicalField b H c k η) 0 1 zero_le_one hc.contDiffOn
  exact ⟨K,hK⟩

theorem active_segment_unique_from_tangent (x m B y n : ℝ→ℝ) (s T a b H c k η : ℝ)
    (hst : s<T) (ha : 0<a ∧ a<1) (hab : a<b) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hη : 0<η) (hc : 0<c) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hcx : Continuous x) (hcm : Continuous m) (hcy : Continuous y) (hcn : Continuous n)
    (hm : m s=a) (hx : x s=(1/2-k*a)/(b-a))
    (hstart : x s=y s ∧ m s=n s)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivWithinAt x (X (x t)*fullF a c (m t)) (Ioi t) t)
    (hmd : ∀ t≥s,HasDerivWithinAt m (η*M (m t)*B t) (Ioi t) t)
    (hB : ∀ t≥s,fullFilippovNormal a b k (x t) (m t) (B t))
    (hstate' : ∀ t∈Icc s T,(0<y t ∧ y t<1) ∧ (0<n t ∧ n t<1))
    (hactive : ∀ t∈Ioo s T,a<n t)
    (hyd : ∀ t∈Ioo s T,HasDerivWithinAt y (activeXVel b H c (y t) (n t)) (Ioi t) t)
    (hnd : ∀ t∈Ioo s T,HasDerivWithinAt n (activeMVel b η k (y t) (n t)) (Ioi t) t) :
    ∀ t∈Icc s T,x t=y t ∧ m t=n t := by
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
    have hact : ∃ V>u,∀ t∈Ioo u V,
        HasDerivWithinAt x (activeXVel b H c (x t) (m t)) (Ioi t) t ∧
        HasDerivWithinAt m (activeMVel b η k (x t) (m t)) (Ioi t) t := by
      rcases eq_or_lt_of_le hu.1 with h|h
      · subst u
        exact filippov_tangent_departs_active x m B s a b H c k η ha hab hab2 hH hη hc hk hI hcx hcm hm hx hstate hxd hmd hB
      · have hmA : a<m u := by rw [huEq.2]; exact hactive u ⟨h,hu.2⟩
        have hnear : ∀ᶠ t in 𝓝 u,a<m t := continuousAt_const.eventually_lt hcm.continuousAt hmA
        obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
        refine ⟨u+ε,by linarith,?_⟩
        intro t ht
        have htS : s≤t := le_trans hu.1 ht.1.le
        have htball : t∈Metric.ball u ε := by
          rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
          linarith [ht.2]
        have hma := hball htball
        constructor
        · have hh:=hxd t htS
          rw [fullF_active a b H c (m t) hab2 hH hma.le] at hh
          exact hh
        · have hh:=hmd t htS
          rw [(hB t htS).2.1 hma] at hh
          exact hh
    obtain ⟨V,hV,hv⟩:=hact
    refine ⟨V,hV,?_⟩
    have hmatch := right_lipschitz_ode_unique F K x m y n u (min V T) hLip hcx hcm hcy hcn huEq
      (fun t ht=>by
        have hs' := hstate t (le_trans hu.1 ht.1.le)
        rw [hF _ _ hs'.1 hs'.2]
        exact (hv t ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩).1)
      (fun t ht=>by
        have hs' := hstate t (le_trans hu.1 ht.1.le)
        rw [hF _ _ hs'.1 hs'.2]
        exact (hv t ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩).2)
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

end
end ViramelisIV
#print axioms ViramelisIV.active_physical_field_clipped_lipschitz
#print axioms ViramelisIV.active_segment_unique_from_tangent