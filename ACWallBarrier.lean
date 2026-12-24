module
public import ACLowerCycleOrOther

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_no_reentry_below (a b c k η s : ℝ) (x m B : ℝ→ℝ)
    (hη : 0<η) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hsol : interiorACFilippovAfter a b c k η s x m B) (hstart : a≤m s) :
    ∀ t≥s,a≤m t := by
  intro T hT
  by_contra hn
  push Not at hn
  have hst : s<T := lt_of_le_of_ne hT (by intro h; linarith [h ▸ hstart])
  obtain ⟨_,hmAc,hd⟩:=hsol.2 T hT
  have hc : ContinuousOn m (Icc s T) := by simpa only [uIcc_of_le hT] using hmAc.continuousOn
  obtain ⟨v,hv,he⟩:=intermediate_value_Icc' hT hc (show a∈Icc (m T) (m s) from ⟨hn.le,hstart⟩)
  let f:=m ∘ clampReal s T
  have hf : Continuous f := by
    apply continuousOn_univ.mp
    apply hc.comp (clampReal_lipschitz s T).continuous.continuousOn
    intro z _
    exact clampReal_mem s T z hT
  let S:= Icc s T ∩ f ⁻¹' ({a}:Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hfe (u : ℝ) (hu : u∈Icc s T) : f u=m u := by
    change m (clampReal s T u)=m u
    rw [clampReal_eq s T u hu]
  obtain ⟨t,ht,htmax⟩:=hcS.exists_isGreatest ⟨v,hv,(hfe v hv).trans he⟩
  have hmt : m t=a := (hfe t ht.1).symm.trans ht.2
  have htT : t<T := lt_of_le_of_ne ht.1.2 (by intro h; linarith [h ▸ hmt])
  have hall : ∀ u∈Ioc t T,m u<a := by
    intro u hu
    by_contra hneg
    push Not at hneg
    obtain ⟨w,hw,hw'⟩:=intermediate_value_Icc' hu.2 (hc.mono (Icc_subset_Icc_left (le_trans ht.1.1 hu.1.le)))
      (show a∈Icc (m T) (m u) from ⟨hn.le,hneg⟩)
    have hwI : w∈Icc s T := ⟨le_trans ht.1.1 (le_trans hu.1.le hw.1),hw.2⟩
    have hwS : w∈S := ⟨hwI,(hfe w hwI).trans hw'⟩
    linarith [htmax hwS,hw.1,hu.1]
  have hsub : uIcc t T⊆uIcc s T := by rw [uIcc_of_le htT.le,uIcc_of_le hT]; exact Icc_subset_Icc_left ht.1.1
  have hneq : ∀ᵐ u : ℝ ∂volume,u≠t := by rw [ae_iff]; simp
  have hder : ∀ᵐ u ∂volume,u∈Icc t T → 0≤deriv m u := by
    filter_upwards [hd,hneq] with u hu hne
    intro hu'
    have hI0 : u∈Icc s T := ⟨le_trans ht.1.1 hu'.1,hu'.2⟩
    obtain ⟨_,hmd,hB⟩:=hu hI0
    have hlt : m u<a := hall u ⟨lt_of_le_of_ne hu'.1 hne.symm,hu'.2⟩
    rw [hmd.deriv,hB.1 hlt]
    have hpos : 0 ≤ inactiveB k (m u) := by
      unfold inactiveB at *
      nlinarith [mul_nonneg hk (sub_nonneg.mpr hlt.le)]
    have hs := (hsol.1 u hI0.1).2
    exact mul_nonneg (mul_nonneg hη.le (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))) hpos
  have hh:=ac_deriv_lower_bound m t T 0 htT.le (hmAc.mono hsub) hder
  linarith

theorem ac_wall_derivative_zero (a b c k η s T : ℝ) (x m B : ℝ→ℝ)
    (hT : s≤T) (hη : 0<η) (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hbound : ∀ t≥s,a≤m t) :
    ∀ᵐ t ∂volume,t∈Icc s T → m t=a → deriv m t=0 ∧ B t=0 ∧ activeB b k (x t) a≤0 := by
  obtain ⟨_,_,hd⟩:=hsol.2 T hT
  have hneq : ∀ᵐ u : ℝ ∂volume,u≠s := by rw [ae_iff]; simp
  filter_upwards [hd,hneq] with t ht hne
  intro hu hm
  obtain ⟨_,hmd,hB⟩:=ht hu
  have hs : s<t := lt_of_le_of_ne hu.1 hne.symm
  have hmin : IsLocalMin m t := by
    filter_upwards [Ioi_mem_nhds hs] with v hv
    rw [hm]
    exact hbound v hv.le
  have h0 := hmin.hasDerivAt_eq_zero hmd
  have hM : 0<η*M (m t) := mul_pos hη (mul_pos (hsol.1 t hu.1).2.1 (sub_pos.mpr (hsol.1 t hu.1).2.2))
  have hB0 : B t=0 := (mul_eq_zero.mp h0).resolve_left hM.ne'
  have haB := (hB.2.2 hm).1
  rw [hB0,hm] at haB
  exact ⟨hmd.deriv.trans h0,hB0,haB⟩

end
end ViramelisIV
#print axioms ViramelisIV.ac_no_reentry_below
#print axioms ViramelisIV.ac_wall_derivative_zero
