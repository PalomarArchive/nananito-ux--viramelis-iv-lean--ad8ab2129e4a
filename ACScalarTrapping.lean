module
public import ACWallBarrier

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

def scalarACAfter (m:ℝ→ℝ) (s:ℝ) : Prop :=
  ∀ v w,s≤v → v≤w → AbsolutelyContinuousOnInterval m v w

theorem ac_scalar_no_reentry_lower (m:ℝ→ℝ) (s a:ℝ)
    (hAc:scalarACAfter m s)
    (hDer:∀ v w,s≤v → v≤w → ∀ᵐ u ∂volume,u∈Icc v w → m u≤a → 0≤deriv m u)
    (hstart:a≤m s) : ∀ t≥s,a≤m t := by
  intro T hT
  by_contra hn
  push Not at hn
  have hst : s<T := lt_of_le_of_ne hT (by intro h; linarith [h ▸ hstart])
  have hmAc:=hAc s T le_rfl hT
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
    filter_upwards [hDer t T ht.1.1 htT.le,hneq] with u hu hne
    intro hu'
    have hlt : m u<a := hall u ⟨lt_of_le_of_ne hu'.1 hne.symm,hu'.2⟩
    exact hu hu' hlt.le
  have hh:=ac_deriv_lower_bound m t T 0 htT.le (hmAc.mono hsub) hder
  linarith

theorem ac_scalar_eventually_above (m:ℝ→ℝ) (s a δ:ℝ)
    (hδ:0<δ) (hAc:scalarACAfter m s)
    (hDer:∀ v w,s≤v → v≤w → ∀ᵐ u ∂volume,u∈Icc v w → m u≤a → δ≤deriv m u) :
    ∀ᶠ t in atTop,a≤m t := by
  have hex : ∃ t≥s,a≤m t := by
    by_contra hn
    push Not at hn
    let T:=s+(a-m s+1)/δ
    have hT:s≤T := by
      unfold T
      exact le_add_of_nonneg_right (div_nonneg (by linarith [hn s le_rfl]) hδ.le)
    have hder : ∀ᵐ u ∂volume,u∈Icc s T → δ≤deriv m u := by
      filter_upwards [hDer s T le_rfl hT] with u hu
      exact fun hv=>hu hv (hn u hv.1).le
    have hh:=ac_deriv_lower_bound m s T δ hT (hAc s T le_rfl hT) hder
    have he:δ*(T-s)=a-m s+1 := by unfold T; field_simp [hδ.ne']; ring
    rw [he] at hh
    linarith [hn T hT]
  obtain ⟨t,ht,hm⟩:=hex
  have hbound:=ac_scalar_no_reentry_lower m t a (fun v w hv hw=>hAc v w (ht.trans hv) hw)
    (fun v w hv hw=>by
      filter_upwards [hDer v w (ht.trans hv) hw] with u hu
      exact fun h h' => hδ.le.trans (hu h h')) hm
  filter_upwards [eventually_ge_atTop t] with u hu
  exact hbound u hu

theorem ac_scalar_eventually_below (m:ℝ→ℝ) (s a δ:ℝ)
    (hδ:0<δ) (hAc:scalarACAfter m s)
    (hDer:∀ v w,s≤v → v≤w → ∀ᵐ u ∂volume,u∈Icc v w → a≤m u → deriv m u≤ -δ) :
    ∀ᶠ t in atTop,m t≤a := by
  have hAc' : scalarACAfter (fun t=>-m t) s := fun v w hv hw=>(hAc v w hv hw).fun_neg
  have hDer' (v w:ℝ) (hv:s≤v) (hw:v≤w) : ∀ᵐ u ∂volume,u∈Icc v w → -m u≤-a → δ≤deriv (fun t=>-m t) u := by
    have hac:=hAc v w hv hw
    filter_upwards [hDer v w hv hw,hac.ae_differentiableAt] with u hu hd
    intro ht ha
    have hmem:u∈uIcc v w := by rwa [uIcc_of_le hw]
    change δ≤deriv (-m) u
    rw [((hd hmem).hasDerivAt.neg).deriv]
    linarith [hu ht (by linarith)]
  filter_upwards [ac_scalar_eventually_above (fun t=>-m t) s (-a) δ hδ hAc' hDer'] with t ht
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.ac_scalar_no_reentry_lower
#print axioms ViramelisIV.ac_scalar_eventually_above
#print axioms ViramelisIV.ac_scalar_eventually_below
