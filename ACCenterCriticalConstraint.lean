module
public import ACHeightCenterLimit

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_bounded_derivative_limit_zero (f v:ℝ→ℝ) (s d:ℝ)
    (hAc:scalarACAfter f s)
    (hbound:∀ t≥s,0≤f t ∧ f t≤1)
    (hDer:∀ a b,s≤a → a≤b → ∀ᵐ t ∂volume,t∈Icc a b → deriv f t=v t)
    (hlim:Tendsto v atTop (𝓝 d)) : d=0 := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have hδ:0< -d/2 := by linarith
    obtain ⟨T,hT⟩:=eventually_atTop.mp ((tendsto_order.mp hlim).2 (d/2) (by linarith))
    let S:=max s T
    have hsS:s≤S := le_max_left _ _
    have hTS:T≤S := le_max_right _ _
    have hAc' : scalarACAfter f S := fun a b ha hb=>hAc a b (hsS.trans ha) hb
    have hDer' (a b:ℝ) (ha:S≤a) (hb:a≤b) : ∀ᵐ t ∂volume,t∈Icc a b → -1≤f t → deriv f t≤ -(-d/2) := by
      filter_upwards [hDer a b (hsS.trans ha) hb] with t ht
      intro ht' _
      rw [ht ht']
      linarith [hT t (hTS.trans (ha.trans ht'.1))]
    have hh:=ac_scalar_eventually_below f S (-1) (-d/2) hδ hAc' hDer'
    obtain ⟨t,ht,hts⟩:=(hh.and (eventually_ge_atTop s)).exists
    linarith [(hbound t hts).1]
  · have hδ:0<d/2 := by linarith
    obtain ⟨T,hT⟩:=eventually_atTop.mp ((tendsto_order.mp hlim).1 (d/2) (by linarith))
    let S:=max s T
    have hsS:s≤S := le_max_left _ _
    have hTS:T≤S := le_max_right _ _
    have hAc' : scalarACAfter f S := fun a b ha hb=>hAc a b (hsS.trans ha) hb
    have hDer' (a b:ℝ) (ha:S≤a) (hb:a≤b) : ∀ᵐ t ∂volume,t∈Icc a b → f t≤2 → d/2≤deriv f t := by
      filter_upwards [hDer a b (hsS.trans ha) hb] with t ht
      intro ht' _
      rw [ht ht']
      exact (hT t (hTS.trans (ha.trans ht'.1))).le
    have hh:=ac_scalar_eventually_above f S 2 (d/2) hδ hAc' hDer'
    obtain ⟨t,ht,hts⟩:=(hh.and (eventually_ge_atTop s)).exists
    linarith [(hbound t hts).2]

theorem ac_center_limit_requires_critical (a b c k η s r:ℝ) (x m B:ℝ→ℝ)
    (hab:a<b) (hb:0<b ∧ b<1) (hη:0<η)
    (hsol:interiorACFilippovAfter a b c k η s x m B)
    (hx:Tendsto x atTop (𝓝 r)) (hm:Tendsto m atTop (𝓝 b)) :
    1/2-k*b=0 := by
  obtain ⟨T,hT⟩:=eventually_atTop.mp (hm (Ioi_mem_nhds hab))
  let S:=max s T
  have hsS:s≤S := le_max_left _ _
  have hTS:T≤S := le_max_right _ _
  let v:=fun t=>activeMVel b η k (x t) (m t)
  have hc : Continuous (fun z:ℝ×ℝ=>activeMVel b η k z.1 z.2) := by unfold activeMVel activeB M; fun_prop
  have hlim:=hc.continuousAt.tendsto.comp (hx.prodMk_nhds hm)
  change Tendsto v atTop (𝓝 (activeMVel b η k r b)) at hlim
  have hac : scalarACAfter m S := by
    intro u w hu hw
    exact (ac_filippov_after_mono a b c k η s u x m B hsol (hsS.trans hu)).2 w hw |>.2.1
  have hDer (u w:ℝ) (hu:S≤u) (hw:u≤w) : ∀ᵐ t ∂volume,t∈Icc u w → deriv m t=v t := by
    have hs:=ac_filippov_after_mono a b c k η s u x m B hsol (hsS.trans hu)
    obtain ⟨_,_,hd⟩:=hs.2 w hw
    filter_upwards [hd] with t ht
    intro ht'
    obtain ⟨_,hmd,hB⟩:=ht ht'
    rw [hB.2.1 (hT t (hTS.trans (hu.trans ht'.1)))] at hmd
    exact hmd.deriv
  have hz:=ac_bounded_derivative_limit_zero m v S _ hac
    (fun t ht=>⟨(hsol.1 t (hsS.trans ht)).2.1.le,(hsol.1 t (hsS.trans ht)).2.2.le⟩) hDer hlim
  unfold activeMVel activeB at hz
  rw [sub_self,mul_zero,add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_pos hη (mul_pos hb.1 (sub_pos.mpr hb.2))).ne'

end
end ViramelisIV
#print axioms ViramelisIV.ac_bounded_derivative_limit_zero
#print axioms ViramelisIV.ac_center_limit_requires_critical
