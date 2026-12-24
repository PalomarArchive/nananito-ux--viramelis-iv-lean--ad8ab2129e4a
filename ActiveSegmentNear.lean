module
public import RightODEDependence
public import ArticleCycleCapture

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem active_segment_near (a b H c k η s T ρ : ℝ) (y n : ℝ→ℝ)
    (hsT : s<T) (hρ : 0<ρ) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hcy : Continuous y) (hcn : Continuous n)
    (hstate' : ∀ t∈Icc s T,(0<y t ∧ y t<1) ∧ (0<n t ∧ n t<1))
    (hmargin : ∀ t∈Icc s T,a+ρ≤n t)
    (hyd : ∀ t∈Ioo s T,HasDerivWithinAt y (activeXVel b H c (y t) (n t)) (Ioi t) t)
    (hnd : ∀ t∈Ioo s T,HasDerivWithinAt n (activeMVel b η k (y t) (n t)) (Ioi t) t) :
    ∃ r>0,∀ x m B : ℝ→ℝ,interiorFilippovAfter a b c k η s x m B →
      |x s-y s|<r → |m s-n s|<r →
      ∀ t∈Icc s T,|x t-y t|<ρ ∧ |m t-n t|<ρ ∧ a<m t := by
  let F:=activePhysicalField b H c k η ∘ clampRect 0 1
  obtain ⟨K,hLip⟩ := active_physical_field_clipped_lipschitz b H c k η
  let E:=Real.exp (4*(K:ℝ)*(T-s))
  have hE : 1≤E := Real.one_le_exp_iff.mpr (by positivity)
  have he : 0<E := by linarith
  let r:=ρ/(2*E)
  have hr : 0<r := div_pos hρ (by positivity)
  have hEr : E*r=ρ/2 := by dsimp [r]; field_simp
  have hrρ : r≤ρ/2 := by
    have hh := mul_le_mul_of_nonneg_right hE hr.le
    linarith
  refine ⟨r,hr,?_⟩
  intro x m B hsol hx hm
  obtain ⟨hcx,hcm,hstate,hxd,hmd,hB⟩:=hsol
  have hF (u v : ℝ) (hu : 0<u ∧ u<1) (hv : 0<v ∧ v<1) :
      F (u,v)=activePhysicalField b H c k η (u,v) := by
    simp only [F,Function.comp_apply]
    rw [clampRect_eq 0 1 (u,v) ⟨⟨hu.1.le,hu.2.le⟩,⟨hv.1.le,hv.2.le⟩⟩]
  have hstart : a<m s := by linarith [hmargin s ⟨le_rfl,hsT.le⟩,(abs_lt.mp hm).1]
  have hbound (U : ℝ) (hU : U∈Icc s T) (hact : ∀ t∈Ioo s U,a<m t) :
      |x U-y U|<ρ ∧ |m U-n U|<ρ := by
    have hh := right_lipschitz_ode_dependence F K x m y n s U hLip hcx hcm hcy hcn
      (fun t ht=>by
        have hst := hstate t ht.1.le
        rw [hF _ _ hst.1 hst.2]
        have h:=hxd t ht.1.le
        rw [fullF_active a b H c (m t) hab2 hH (hact t ht).le] at h
        exact h)
      (fun t ht=>by
        have hst := hstate t ht.1.le
        rw [hF _ _ hst.1 hst.2]
        have h:=hmd t ht.1.le
        rw [(hB t ht.1.le).2.1 (hact t ht)] at h
        exact h)
      (fun t ht=>by
        have ht' : t∈Ioo s T := ⟨ht.1,lt_of_lt_of_le ht.2 hU.2⟩
        have hs' := hstate' t ⟨ht'.1.le,ht'.2.le⟩
        rw [hF _ _ hs'.1 hs'.2]
        exact hyd t ht')
      (fun t ht=>by
        have ht' : t∈Ioo s T := ⟨ht.1,lt_of_lt_of_le ht.2 hU.2⟩
        have hs' := hstate' t ⟨ht'.1.le,ht'.2.le⟩
        rw [hF _ _ hs'.1 hs'.2]
        exact hnd t ht') U ⟨hU.1,le_rfl⟩
    have heU : Real.exp (4*(K:ℝ)*(U-s))≤E := Real.exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right hU.2 s) (show 0≤4*(K:ℝ) by positivity)
      exact hh)
    have hsq : (x s-y s)^2+(m s-n s)^2<2*r^2 := by
      have h1 := mul_pos (sub_pos.mpr hx) (add_pos_of_nonneg_of_pos (abs_nonneg (x s-y s)) hr)
      have h2 := mul_pos (sub_pos.mpr hm) (add_pos_of_nonneg_of_pos (abs_nonneg (m s-n s)) hr)
      nlinarith [sq_abs (x s-y s),sq_abs (m s-n s)]
    have htot : (x U-y U)^2+(m U-n U)^2<ρ^2 := by
      have h1 := mul_le_mul_of_nonneg_right heU (show 0≤(x s-y s)^2+(m s-n s)^2 by positivity)
      have h2 := mul_lt_mul_of_pos_left hsq he
      have h3 := mul_le_mul_of_nonneg_left hrρ hρ.le
      have h4 : E*(2*r^2)=ρ*r := by calc
        _=2*r*(E*r) := by ring
        _=ρ*r := by rw [hEr]; ring
      rw [h4] at h2
      nlinarith
    constructor
    · by_contra hn
      have hn' := le_of_not_gt hn
      have hp := mul_nonneg (sub_nonneg.mpr hn') (show 0≤|x U-y U|+ρ by positivity)
      nlinarith [sq_abs (x U-y U),sq_nonneg (m U-n U)]
    · by_contra hn
      have hn' := le_of_not_gt hn
      have hp := mul_nonneg (sub_nonneg.mpr hn') (show 0≤|m U-n U|+ρ by positivity)
      nlinarith [sq_abs (m U-n U),sq_nonneg (x U-y U)]
  have hall : ∀ t∈Icc s T,a<m t := by
    by_contra! h
    obtain ⟨t,ht,htm⟩:=h
    let S:= Icc s T ∩ m ⁻¹' Iic a
    have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage hcm)
    obtain ⟨u,hu,huMin⟩:=hS.exists_isLeast ⟨t,ht,htm⟩
    have hu' : u∈Icc s T := hu.1
    have hact : ∀ v∈Ioo s u,a<m v := by
      intro v hv
      by_contra! hv'
      exact (not_le_of_gt hv.2) (huMin ⟨⟨hv.1.le,le_trans hv.2.le hu'.2⟩,hv'⟩)
    have hh := (hbound u hu' hact).2
    have huM : m u≤a := hu.2
    linarith [hmargin u hu',(abs_lt.mp hh).1]
  intro t ht
  have hh:=hbound t ht (fun u hu=>hall u ⟨hu.1.le,le_trans hu.2.le ht.2⟩)
  exact ⟨hh.1,hh.2,hall t ht⟩

end
end ViramelisIV
#print axioms ViramelisIV.active_segment_near
