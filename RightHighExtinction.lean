module
public import RightEnergy
public import LowerHighCost

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem lower_high_cost_right_extinction (x m Bval : ℝ→ℝ) (s a b η k c : ℝ)
    (ha : 0<a ∧ a<b) (hb : b<1) (hη : 0<η) (hk : 1/(2*a)≤k) (hc : 0<c)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<b))
    (hxd : ∀ t≥s,HasDerivAt x (X (x t)*fullF a c (m t)) t)
    (hcm : Continuous m)
    (hmd : ∀ t≥s,HasDerivWithinAt m (η*M (m t)*Bval t) (Ioi t) t)
    (hB : ∀ t≥s,(m t<a → Bval t=inactiveB k (m t)) ∧
       (a≤m t → activeB b k (x t) (m t)≤Bval t ∧ Bval t≤ inactiveB k (m t))) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k))) := by
  have hk0 : 0<k := lt_of_lt_of_le (div_pos (by norm_num) (mul_pos (by norm_num) ha.1)) hk
  let r:=1/(2*k)
  have hra : r≤a := (div_le_iff₀ (show 0<2*k by positivity)).mpr (by
    have hh := (div_le_iff₀ (show 0<2*a by linarith [ha.1])).mp hk
    nlinarith)
  have hr : 0<r ∧ r<1 := ⟨div_pos (by norm_num) (mul_pos (by norm_num) hk0),by linarith [ha.2,hb]⟩
  let V:=fun t=>binaryEntropyGap r (m t)
  let W:=fun t=>η*(m t-r)*Bval t
  let g:=fun t=>η*M (m t)*Bval t
  have hV : ∀ t≥s,HasDerivWithinAt V (W t) (Ioi t) t := by
    intro t ht
    have hh := (hstate t ht).2
    have hm : 0<m t ∧ m t<1 := ⟨hh.1,lt_trans hh.2 hb⟩
    have h := (entropy_deriv r (m t) hm).comp_hasDerivWithinAt t (hmd t ht)
    convert h using 1
    · rfl
    · have hX : X (m t)≠0 := by unfold X; exact (mul_pos hm.1 (sub_pos.mpr hm.2)).ne'
      unfold W M X at *
      field_simp [hm.1.ne',sub_ne_zero.mpr hm.2.ne']
  have hVb : ∀ t≥s,0≤V t := by
    intro t ht
    exact entropy_nonnegative r (m t) ⟨hr.1.le,hr.2.le⟩ ⟨(hstate t ht).2.1,lt_trans (hstate t ht).2.2 hb⟩
  have hdrop : ∀ t≥s,W t≤ -(η*k)*(m t-r)^2 := by
    intro t ht
    have hh := lower_high_cost_scalar_dissipation a b k η r (m t) (Bval t) hk0 hη rfl hra
      ⟨(hB t ht).1,fun h=>((hB t ht).2 h).2⟩
    dsimp [W]; linarith
  obtain ⟨C,hC,hCb⟩ := activeMVel_bound b η k
  have hgB : ∀ t≥s, |g t|≤C := by
    intro t ht
    have hh := hstate t ht
    have hm1 : m t<1 := lt_trans hh.2.2 hb
    have h0 := hCb 0 (m t) (by norm_num) (by norm_num) hh.2.1.le hm1.le
    have h1 := hCb (x t) (m t) hh.1.1.le hh.1.2.le hh.2.1.le hm1.le
    have hM : 0≤η*M (m t) := by unfold M; exact mul_nonneg hη.le (mul_nonneg hh.2.1.le (sub_nonneg.mpr hm1.le))
    have he : activeMVel b η k 0 (m t)=η*M (m t)*inactiveB k (m t) := by unfold activeMVel activeB inactiveB; ring
    rw [he] at h0
    rcases lt_or_ge (m t) a with h|h
    · simpa only [g,(hB t ht).1 h] using h0
    · obtain ⟨hlo,hhi⟩ := (hB t ht).2 h
      have hhlo := mul_le_mul_of_nonneg_left hlo hM
      have hhhi := mul_le_mul_of_nonneg_left hhi hM
      rw [abs_le] at h0 h1 ⊢
      exact ⟨le_trans h1.1 hhlo,le_trans hhhi h0.2⟩
  have hVcont : ContinuousOn V (Ici s) := by
    intro t ht
    have hh := (hstate t ht).2
    exact ((entropy_deriv r (m t) ⟨hh.1,lt_trans hh.2 hb⟩).continuousAt.comp hcm.continuousAt).continuousWithinAt
  have hm := right_lyapunov_quadratic_convergence m V g W s r (η*k) C 0 (mul_pos hη hk0) hC hcm.continuousOn hVcont hmd hV hgB hVb hdrop
  refine ⟨?_,hm⟩
  have hf : Tendsto (fun t=>fullF a c (m t)) atTop (𝓝 (-c)) := by
    have h := (fullF_continuous a c).continuousAt.tendsto.comp hm
    rw [fullF_inactive a c r hra] at h
    exact h
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_order.mp hf).2 (-c/2) (by linarith))
  let S:=max s T
  apply logit_decay_limit_zero x (fun t=>fullF a c (m t)) S (c/2) (by positivity)
  · exact fun t ht=>(hstate t (le_trans (le_max_left _ _) ht)).1
  · exact fun t ht=>hxd t (le_trans (le_max_left _ _) ht)
  · intro t ht
    have h := hT t (le_trans (le_max_right _ _) ht)
    linarith

end
end ViramelisIV
#print axioms ViramelisIV.lower_high_cost_right_extinction
