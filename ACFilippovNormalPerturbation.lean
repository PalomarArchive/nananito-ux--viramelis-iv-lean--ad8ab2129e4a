module
public import ACScalarTrapping
public import ACLowerEnergy

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_filippov_logit_data (a b c k η s:ℝ) (x m B:ℝ→ℝ)
    (hsol:interiorACFilippovAfter a b c k η s x m B) :
    scalarACAfter (fun t=>logit (m t)) s ∧
    ∀ v w,s≤v → v≤w → ∀ᵐ t ∂volume,t∈Icc v w → deriv (fun u=>logit (m u)) t=η*B t := by
  constructor
  · intro v w hv hw
    have hsolv := ac_filippov_after_mono a b c k η s v x m B hsol hv
    have hm := (hsolv.2 w hw).2.1
    apply ac_comp_smooth_open m logit (fun z=>1/X z) v w 0 1 hw hm
      (fun t ht=>(hsolv.1 t ht.1).2) (fun z hz=>logit_deriv z hz)
    intro z hz
    have hzX : X z≠0 := (mul_pos hz.1 (sub_pos.mpr hz.2)).ne'
    have hX : ContinuousAt (fun z:ℝ=>X z) z := by unfold X; fun_prop
    exact (continuousAt_const.div hX hzX).continuousWithinAt
  · intro v w hv hw
    have hsolv := ac_filippov_after_mono a b c k η s v x m B hsol hv
    obtain ⟨_,_,hd⟩:=hsolv.2 w hw
    filter_upwards [hd] with t ht
    intro ht'
    have hmd:= (ht ht').2.1
    have hmd' : HasDerivAt m (X (m t)*(η*B t)) t := by
      convert hmd using 1
      unfold X M
      ring
    exact (logit_derivative_along m t (η*B t) (hsolv.1 t ht'.1).2 hmd').deriv

theorem full_filippov_normal_perturbation (a b k x m B:ℝ)
    (hb : 0≤b ∧ b≤1) (hx:0≤x) (hm:0≤m ∧ m≤1)
    (hB:fullFilippovNormal a b k x m B) :
    |B-inactiveB k m|≤x := by
  have ha : -x≤activeB b k x m-inactiveB k m ∧ activeB b k x m-inactiveB k m≤x := by
    unfold activeB inactiveB
    constructor
    · nlinarith [mul_nonneg hx (show 0≤m-b+1 by linarith [hb.2,hm.1])]
    · nlinarith [mul_nonneg hx (show 0≤1-m+b by linarith [hb.1,hm.2])]
  rcases lt_trichotomy m a with h|h|h
  · rw [hB.1 h,sub_self,abs_zero]
    exact hx
  · obtain ⟨h1,h2⟩:=hB.2.2 h
    exact abs_le.mpr ⟨by linarith [ha.1],by linarith⟩
  · rw [hB.2.1 h]
    exact abs_le.mpr ha

theorem ac_normal_perturbation_small (a b c k η s:ℝ) (x m B:ℝ→ℝ)
    (hb : 0≤b ∧ b≤1) (hsol:interiorACFilippovAfter a b c k η s x m B)
    (hx:Tendsto x atTop (𝓝 0)) :
    ∀ e>0,∃ S≥s,∀ v w,S≤v → v≤w → ∀ᵐ t ∂volume,t∈Icc v w → |B t-inactiveB k (m t)|≤e := by
  intro e he
  obtain ⟨T,hT⟩:=eventually_atTop.mp ((tendsto_order.mp hx).2 e he)
  let S:=max s T
  have hsS:s≤S := le_max_left _ _
  have hTS:T≤S := le_max_right _ _
  refine ⟨S,hsS,?_⟩
  intro v w hv hw
  have hsolv:=ac_filippov_after_mono a b c k η s v x m B hsol (hsS.trans hv)
  obtain ⟨_,_,hd⟩:=hsolv.2 w hw
  filter_upwards [hd] with t ht
  intro ht'
  have hh:=hsolv.1 t ht'.1
  have h:=full_filippov_normal_perturbation a b k (x t) (m t) (B t) hb hh.1.1.le ⟨hh.2.1.le,hh.2.2.le⟩ (ht ht').2.2
  exact h.trans (hT t (hTS.trans (hv.trans ht'.1))).le

end
end ViramelisIV
#print axioms ViramelisIV.ac_filippov_logit_data
#print axioms ViramelisIV.full_filippov_normal_perturbation
#print axioms ViramelisIV.ac_normal_perturbation_small
