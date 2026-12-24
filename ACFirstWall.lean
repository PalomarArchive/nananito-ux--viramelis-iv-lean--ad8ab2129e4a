module
public import ACOutsideThresholds

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_first_wall_contact (m : ℝ→ℝ) (s T a : ℝ)
    (hT : s<T) (hm : AbsolutelyContinuousOnInterval m s T)
    (hstart : a<m s) (hcontact : m T≤a) :
    ∃ t∈Ioc s T,m t=a ∧ ∀ u∈Ico s t,a<m u := by
  have hc : ContinuousOn m (Icc s T) := by simpa only [uIcc_of_le hT.le] using hm.continuousOn
  obtain ⟨v,hv,he⟩:=intermediate_value_Icc' hT.le hc (show a∈Icc (m T) (m s) from ⟨hcontact,hstart.le⟩)
  let f:=m ∘ clampReal s T
  have hf : Continuous f := by
    apply continuousOn_univ.mp
    apply hc.comp (clampReal_lipschitz s T).continuous.continuousOn
    intro u _
    exact clampReal_mem s T u hT.le
  let S:= Icc s T ∩ f ⁻¹' ({a}:Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hfe (u : ℝ) (hu : u∈Icc s T) : f u=m u := by
    change m (clampReal s T u)=m u
    rw [clampReal_eq s T u hu]
  obtain ⟨t,ht,htmin⟩:=hcS.exists_isLeast ⟨v,hv,(hfe v hv).trans he⟩
  have hmT : m t=a := (hfe t ht.1).symm.trans ht.2
  have hst : s<t := lt_of_le_of_ne ht.1.1 (by intro h; linarith [h ▸ hstart,hmT])
  refine ⟨t,⟨hst,ht.1.2⟩,hmT,?_⟩
  intro u hu
  by_contra hn
  push Not at hn
  obtain ⟨w,hw,hw'⟩:=intermediate_value_Icc' hu.1 (hc.mono (Icc_subset_Icc_right (le_trans hu.2.le ht.1.2)))
    (show a∈Icc (m u) (m s) from ⟨hn,hstart.le⟩)
  have hwI : w∈Icc s T := ⟨hw.1,le_trans hw.2 (le_trans hu.2.le ht.1.2)⟩
  have hwS : w∈S := ⟨hwI,(hfe w hwI).trans hw'⟩
  linarith [htmin hwS,hw.2,hu.2]

theorem ac_first_wall_approach_nonpositive (a b c k η s T : ℝ) (x m B : ℝ→ℝ)
    (hη : 0<η) (hT : s<T)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hm : m T=a) (hbefore : ∀ t∈Ico s T,a<m t) :
    activeB b k (x T) a≤0 := by
  by_contra hn
  push Not at hn
  obtain ⟨hxAc,hmAc,hd⟩:=hsol.2 T hT.le
  have hcx : ContinuousOn x (Icc s T) := by simpa only [uIcc_of_le hT.le] using hxAc.continuousOn
  have hcm : ContinuousOn m (Icc s T) := by simpa only [uIcc_of_le hT.le] using hmAc.continuousOn
  let F:=fun t=>activeMVel b η k (x t) (m t)
  have hF : ContinuousOn F (Icc s T) := by unfold F activeMVel M activeB; fun_prop
  have hpos : 0<F T := by
    unfold F activeMVel
    have hh := (hsol.1 T hT.le).2
    exact mul_pos (mul_pos hη (mul_pos hh.1 (sub_pos.mpr hh.2))) (by rwa [hm])
  let δ:=F T/2
  have hδ : 0<δ := div_pos hpos (by norm_num)
  have he : ∀ᶠ u in 𝓝[Icc s T] T,δ<F u := continuousWithinAt_const.eventually_lt (hF T ⟨hT.le,le_rfl⟩) (by unfold δ; linarith)
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhdsWithin_iff.mp he
  let v:=max s (T-ε/2)
  have hvs : s≤v := le_max_left _ _
  have hvT : v<T := max_lt hT (by linarith)
  have hnear (u : ℝ) (hu : u∈Icc v T) : δ<F u := by
    apply hball
    refine ⟨?_,⟨le_trans hvs hu.1,hu.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2)]
    linarith [le_max_right s (T-ε/2),hu.1]
  have hsub : uIcc v T ⊆ uIcc s T := by rw [uIcc_of_le hvT.le,uIcc_of_le hT.le]; exact Icc_subset_Icc_left hvs
  have hAc:=hmAc.mono hsub
  -- Exclude the endpoint T, which has measure zero.
  have hneq : ∀ᵐ u : ℝ ∂volume,u≠T := by
    rw [ae_iff]
    simp
  have hder : ∀ᵐ u ∂volume,u∈Icc v T → δ≤deriv m u := by
    filter_upwards [hd,hneq] with u hu hne
    intro hu'
    have hI : u∈Icc s T := ⟨le_trans hvs hu'.1,hu'.2⟩
    obtain ⟨_,hmd,hB⟩:=hu hI
    rw [hmd.deriv,hB.2.1 (hbefore u ⟨hI.1,lt_of_le_of_ne hu'.2 hne⟩)]
    exact (hnear u hu').le
  have hh:=ac_deriv_lower_bound m v T δ hvT.le hAc hder
  have hmV := hbefore v ⟨hvs,hvT⟩
  linarith [mul_pos hδ (sub_pos.mpr hvT)]

theorem ac_inactive_reaches_wall (a b c k η s : ℝ) (x m B : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hη : 0<η) (hk : 0≤k) (hI : 0 < inactiveB k a)
    (hsol : interiorACFilippovAfter a b c k η s x m B) (hstart : m s≤a) :
    ∃ t≥s,m t=a := by
  by_contra hn
  have hlt : m s<a := lt_of_le_of_ne hstart (fun h=>hn ⟨s,le_rfl,h⟩)
  let f:=fun t=>logit (m t)
  let D:=η*inactiveB k a
  have hD : 0<D := mul_pos hη hI
  let T:=s+(logit a-logit (m s)+1)/D
  have hlog := logit_strictMono_unit (hsol.1 s le_rfl).2 ha hlt
  have hT : s<T := by unfold T; linarith [div_pos (show 0<logit a-logit (m s)+1 by linarith) hD]
  obtain ⟨_,hmAc,hd⟩:=hsol.2 T hT.le
  have hcm : ContinuousOn m (Icc s T) := by simpa only [uIcc_of_le hT.le] using hmAc.continuousOn
  have hall : ∀ t∈Icc s T,m t<a := by
    intro t ht
    by_contra hneg
    push Not at hneg
    obtain ⟨u,hu,hu'⟩:=intermediate_value_Icc ht.1 (hcm.mono (Icc_subset_Icc_right ht.2))
      (show a∈Icc (m s) (m t) from ⟨hlt.le,hneg⟩)
    exact hn ⟨u,hu.1,hu'⟩
  -- smooth inactive field on the entire finite interval, yielding the logit inequality.
  let g:=fun t=>η*M (m t)*inactiveB k (m t)
  have hg : ContinuousOn g (Icc s T) := by unfold g M inactiveB; fun_prop
  have hmd : ∀ᵐ t ∂volume,t∈Icc s T → HasDerivAt m (g t) t := by
    filter_upwards [hd] with t ht
    intro hu
    obtain ⟨_,hder,hB⟩:=ht hu
    rw [hB.1 (hall t hu)] at hder
    exact hder
  have hms := ac_rhs_continuous_derivative m g s T hT hmAc hg hmd
  have hfc : ContinuousOn f (Icc s T) := by
    intro z hz
    exact ((logit_deriv (m z) (hsol.1 z hz.1).2).continuousAt.comp_continuousWithinAt (hcm z hz))
  have hfd : ∀ t∈Ioo s T,HasDerivAt f (η*inactiveB k (m t)) t := by
    intro t ht
    have hm := (hsol.1 t ht.1.le).2
    have hh := (logit_deriv (m t) hm).comp t (hms t ht)
    have hM : M (m t)≠0 := (mul_pos hm.1 (sub_pos.mpr hm.2)).ne'
    convert hh using 1
    · rfl
    · unfold g
      change η*inactiveB k (m t)=(1/M (m t))*(η*M (m t)*inactiveB k (m t))
      field_simp [hM]
  have hv (t : ℝ) (ht : t∈Ioo s T) : D≤η*inactiveB k (m t) := by
    have hh := mul_le_mul_of_nonneg_left (hall t ⟨ht.1.le,ht.2.le⟩).le hk
    unfold D inactiveB
    nlinarith [mul_le_mul_of_nonneg_left hh hη.le]
  have he:=right_deriv_lower_bound f (fun t=>η*inactiveB k (m t)) s T D hT.le hfc
    (fun t ht=>(hfd t ht).hasDerivWithinAt) hv
  have hprod : D*(T-s)=logit a-logit (m s)+1 := by unfold T; field_simp [hD.ne']; ring
  rw [hprod] at he
  have hlog' := logit_strictMono_unit (hsol.1 T hT.le).2 ha (hall T ⟨hT.le,le_rfl⟩)
  unfold f at he
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.ac_first_wall_contact
#print axioms ViramelisIV.ac_first_wall_approach_nonpositive
#print axioms ViramelisIV.ac_inactive_reaches_wall
