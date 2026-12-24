module
public import RightFilippovAC

@[expose] public section


open Set Filter MeasureTheory
namespace ViramelisIV
noncomputable section

theorem ac_deriv_upper_bound (f : ℝ→ℝ) (s T C : ℝ) (hT : s≤T)
    (hf : AbsolutelyContinuousOnInterval f s T)
    (hd : ∀ᵐ t ∂volume,t∈Icc s T → deriv f t≤C) :
    f T-f s≤C*(T-s) := by
  let g:=fun t=>f t-C*t
  have hlin : AbsolutelyContinuousOnInterval (fun t:ℝ=>C*t) s T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    apply ContDiff.contDiffOn
    fun_prop
  have hg : AbsolutelyContinuousOnInterval g s T := hf.fun_sub hlin
  have he : ∀ᵐ t ∂volume,t∈Icc s T → deriv g t≤0 := by
    filter_upwards [hd,hf.ae_differentiableAt] with t ht ht'
    intro hmem
    have hu : t∈uIcc s T := by rwa [uIcc_of_le hT]
    have hgd : HasDerivAt g (deriv f t-C) t := by
      convert (ht' hu).hasDerivAt.sub ((hasDerivAt_id t).const_mul C) using 1
      · rfl
      · simp
    rw [hgd.deriv]
    linarith [ht hmem]
  have h := ac_nonincreasing_endpoint g s T hT hg he
  unfold g at h
  linarith

theorem ac_deriv_lower_bound (f : ℝ→ℝ) (s T C : ℝ) (hT : s≤T)
    (hf : AbsolutelyContinuousOnInterval f s T)
    (hd : ∀ᵐ t ∂volume,t∈Icc s T → C≤deriv f t) :
    C*(T-s)≤f T-f s := by
  let g:=fun t=> -f t
  have hg : AbsolutelyContinuousOnInterval g s T := hf.fun_neg
  have he : ∀ᵐ t ∂volume,t∈Icc s T → deriv g t≤ -C := by
    filter_upwards [hd,hf.ae_differentiableAt] with t ht ht'
    intro hmem
    have hu : t∈uIcc s T := by rwa [uIcc_of_le hT]
    have hgd : HasDerivAt g (-deriv f t) t := (ht' hu).hasDerivAt.neg
    rw [hgd.deriv]
    linarith [ht hmem]
  have h := ac_deriv_upper_bound g s T (-C) hT hg he
  unfold g at h
  linarith

theorem ac_deriv_abs_bound (f : ℝ→ℝ) (s T C : ℝ) (hT : s≤T)
    (hf : AbsolutelyContinuousOnInterval f s T)
    (hd : ∀ᵐ t ∂volume,t∈Icc s T → |deriv f t|≤C) :
    |f T-f s|≤C*(T-s) := by
  have h1 := ac_deriv_upper_bound f s T C hT hf (by
    filter_upwards [hd] with t ht
    exact fun hm=>(abs_le.mp (ht hm)).2)
  have h2 := ac_deriv_lower_bound f s T (-C) hT hf (by
    filter_upwards [hd] with t ht
    exact fun hm=>(abs_le.mp (ht hm)).1)
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem ac_filippov_speed_bound (a b c k η s : ℝ) (x m B : ℝ→ℝ)
    (ha : 0<a) (hb : 0<b ∧ b<1) (hη : 0<η)
    (hsol : interiorACFilippovAfter a b c k η s x m B) :
    ∀ T≥s, |x T-x s|≤(1+|c|)*(T-s) ∧ |m T-m s|≤η*(2+|k|)*(T-s) := by
  intro T hT
  obtain ⟨hx,hm,hd⟩:=hsol.2 T hT
  have he : ∀ᵐ t ∂volume,t∈Icc s T → |deriv x t|≤1+|c| ∧ |deriv m t|≤η*(2+|k|) := by
    filter_upwards [hd] with t ht
    intro htS
    obtain ⟨hxd,hmd,hB⟩:=ht htS
    rw [hxd.deriv,hmd.deriv]
    have hh := hsol.1 t htS.1
    exact interior_filippov_speed a b c k η (x t) (m t) (B t) ha hb hη hh.1 hh.2 hB
  exact ⟨ac_deriv_abs_bound x s T (1+|c|) hT hx (by
    filter_upwards [he] with t ht; exact fun h=>(ht h).1),
    ac_deriv_abs_bound m s T (η*(2+|k|)) hT hm (by
    filter_upwards [he] with t ht; exact fun h=>(ht h).2)⟩

theorem ac_filippov_after_mono (a b c k η s t : ℝ) (x m B : ℝ→ℝ)
    (hsol : interiorACFilippovAfter a b c k η s x m B) (hst : s≤t) :
    interiorACFilippovAfter a b c k η t x m B := by
  refine ⟨fun u hu=>hsol.1 u (le_trans hst hu),?_⟩
  intro T hT
  obtain ⟨hx,hm,hd⟩:=hsol.2 T (le_trans hst hT)
  have hsub : uIcc t T⊆uIcc s T := by
    rw [uIcc_of_le hT,uIcc_of_le (le_trans hst hT)]
    exact fun u hu=>⟨le_trans hst hu.1,hu.2⟩
  refine ⟨hx.mono hsub,hm.mono hsub,?_⟩
  filter_upwards [hd] with u hu
  exact fun h=>hu ⟨le_trans hst h.1,h.2⟩

end
end ViramelisIV
#print axioms ViramelisIV.ac_deriv_upper_bound
#print axioms ViramelisIV.ac_deriv_lower_bound
#print axioms ViramelisIV.ac_deriv_abs_bound
#print axioms ViramelisIV.ac_filippov_speed_bound
#print axioms ViramelisIV.ac_filippov_after_mono
