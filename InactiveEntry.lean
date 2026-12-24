module
public import RightEnergy
public import LowerHighCost

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem right_no_reentry_below (f v : ℝ→ℝ) (s b : ℝ)
    (hc : Continuous f) (hstart : b≤f s)
    (hd : ∀ t≥s,HasDerivWithinAt f (v t) (Ioi t) t)
    (hv : ∀ t≥s,f t<b → 0≤v t) :
    ∀ t≥s,b≤f t := by
  intro t ht
  by_contra hn
  push Not at hn
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' ht hc.continuousOn (show b∈Icc (f t) (f s) from ⟨hn.le,hstart⟩)
  let S:= Icc s t ∩ f ⁻¹' ({b}:Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨u,hu⟩ := hcS.exists_isGreatest (show S.Nonempty from ⟨z,⟨hz,hz'⟩⟩)
  have hus : s≤u := hu.1.1.1
  have hut : u≤t := hu.1.1.2
  have hfu : f u=b := hu.1.2
  have hbetween : ∀ v∈Ioo u t,f v<b := by
    intro w hw
    by_contra hh
    push Not at hh
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hw.2.le hc.continuousOn
      (show b∈Icc (f t) (f w) from ⟨hn.le,hh⟩)
    have hyS : y∈S := ⟨⟨le_trans hus (le_trans hw.1.le hy.1),hy.2⟩,hy'⟩
    linarith [hu.2 hyS,hy.1,hw.1]
  have h := right_deriv_lower_bound f v u t 0 hut hc.continuousOn
    (fun z hz=>hd z (le_trans hus hz.1.le)) (fun z hz=>hv z (le_trans hus hz.1.le) (hbetween z hz))
  linarith

theorem inactive_finite_wall_hit (m v : ℝ→ℝ) (s a η k : ℝ)
    (ha : 0<a ∧ a<1) (hη : 0<η) (hk : 0≤k) (hkA : k<1/(2*a))
    (hcm : Continuous m) (hstate : ∀ t≥s,0<m t ∧ m t<1)
    (hmd : ∀ t≥s,HasDerivWithinAt m (v t) (Ioi t) t)
    (hinactive : ∀ t≥s,m t<a → v t=η*M (m t)*inactiveB k (m t)) :
    ∃ T≥s,a≤m T := by
  by_contra hn
  push Not at hn
  have hB : 0<1/2-k*a := by
    have hh := (lt_div_iff₀ (show 0<2*a by linarith [ha.1])).mp hkA
    nlinarith
  have hvel : ∀ t≥s,0≤v t := by
    intro t ht
    have hh := hstate t ht
    rw [hinactive t ht (hn t ht)]
    have hg : 0≤ inactiveB k (m t) := by
      unfold inactiveB
      nlinarith [mul_nonneg hk (sub_nonneg.mpr (hn t ht).le)]
    unfold M
    exact mul_nonneg (mul_nonneg hη.le (mul_nonneg hh.1.le (sub_nonneg.mpr hh.2.le))) hg
  have hmono : ∀ t≥s,m s≤m t := by
    intro t ht
    have h := right_deriv_lower_bound m v s t 0 ht hcm.continuousOn
      (fun z hz=>hmd z hz.1.le) (fun z hz=>hvel z hz.1.le)
    linarith
  let δ:=η*(m s*(1-a))*(1/2-k*a)
  have hδ : 0<δ := mul_pos (mul_pos hη (mul_pos (hstate s le_rfl).1 (sub_pos.mpr ha.2))) hB
  have huniform : ∀ t≥s,δ≤v t := by
    intro t ht
    rw [hinactive t ht (hn t ht)]
    have hM : m s*(1-a)≤M (m t) := by
      unfold M
      exact mul_le_mul (hmono t ht) (by linarith [hn t ht]) (sub_nonneg.mpr ha.2.le) (hstate t ht).1.le
    have hB' : 1/2-k*a≤ inactiveB k (m t) := by
      unfold inactiveB
      nlinarith [mul_nonneg hk (sub_nonneg.mpr (hn t ht).le)]
    unfold δ
    apply mul_le_mul (mul_le_mul_of_nonneg_left hM hη.le) hB' hB.le
    exact mul_nonneg hη.le (le_trans (mul_nonneg (hstate s le_rfl).1.le (sub_nonneg.mpr ha.2.le)) hM)
  let T:=s+2/δ
  have ht : s≤T := by unfold T; exact le_add_of_nonneg_right (div_nonneg (by norm_num) hδ.le)
  have h := right_deriv_lower_bound m v s T δ ht hcm.continuousOn
    (fun z hz=>hmd z hz.1.le) (fun z hz=>huniform z hz.1.le)
  have he : δ*(T-s)=2 := by unfold T; field_simp [hδ.ne']; ring
  rw [he] at h
  linarith [(hstate T ht).2,(hstate s le_rfl).1]

theorem inactive_eventually_active_or_wall (m v : ℝ→ℝ) (s a η k : ℝ)
    (ha : 0<a ∧ a<1) (hη : 0<η) (hk : 0≤k) (hkA : k<1/(2*a))
    (hcm : Continuous m) (hstate : ∀ t≥s,0<m t ∧ m t<1)
    (hmd : ∀ t≥s,HasDerivWithinAt m (v t) (Ioi t) t)
    (hinactive : ∀ t≥s,m t<a → v t=η*M (m t)*inactiveB k (m t)) :
    ∃ T≥s,∀ t≥T,a≤m t := by
  obtain ⟨T,hT,hTa⟩ := inactive_finite_wall_hit m v s a η k ha hη hk hkA hcm hstate hmd hinactive
  refine ⟨T,hT,right_no_reentry_below m v T a hcm hTa (fun t ht=>hmd t (le_trans hT ht)) ?_⟩
  intro t ht hma
  have hts := le_trans hT ht
  have hh := hstate t hts
  have hB : 0<1/2-k*a := by
    have h := (lt_div_iff₀ (show 0<2*a by linarith [ha.1])).mp hkA
    nlinarith
  have hB' : 0≤ inactiveB k (m t) := by unfold inactiveB; nlinarith [mul_nonneg hk (sub_nonneg.mpr hma.le)]
  rw [hinactive t hts hma]
  unfold M
  exact mul_nonneg (mul_nonneg hη.le (mul_nonneg hh.1.le (sub_nonneg.mpr hh.2.le))) hB'

end
end ViramelisIV
#print axioms ViramelisIV.right_no_reentry_below
#print axioms ViramelisIV.inactive_finite_wall_hit
#print axioms ViramelisIV.inactive_eventually_active_or_wall
