module
public import ACStripInvariant

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_high_cost_extinction (x m B : ℝ→ℝ) (s a b η k c : ℝ)
    (ha : 0<a ∧ a<b) (hb : b<1) (hη : 0<η) (hk : 1/(2*a)≤k) (hc : 0<c)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hstrip : ∀ t≥s,m t<b) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k))) := by
  have hb' : 0<b ∧ b<1 := ⟨lt_trans ha.1 ha.2,hb⟩
  have hk0 : 0<k := lt_of_lt_of_le (div_pos (by norm_num) (mul_pos (by norm_num) ha.1)) hk
  let r:=1/(2*k)
  have hra : r≤a := (div_le_iff₀ (show 0<2*k by positivity)).mpr (by
    have hh := (div_le_iff₀ (show 0<2*a by linarith [ha.1])).mp hk
    nlinarith)
  have hr : 0<r ∧ r<1 := ⟨div_pos (by norm_num) (mul_pos (by norm_num) hk0),by linarith [ha.2,hb]⟩
  let V:=fun t=>binaryEntropyGap r (m t)
  let δ:=η*k
  let C:=η*(2+|k|)
  have hmb : ∀ t u,s≤t → t≤u → |m u-m t|≤C*(u-t) := by
    intro t u ht htu
    exact (ac_filippov_speed_bound a b c k η t x m B ha.1 hb' hη
      (ac_filippov_after_mono a b c k η s t x m B hsol ht) u htu).2
  have hVb : ∀ t≥s,0≤V t := fun t ht=>entropy_nonnegative r (m t) ⟨hr.1.le,hr.2.le⟩ (hsol.1 t ht).2
  have hdrop : ∀ v w,s≤v → v≤w → AbsolutelyContinuousOnInterval V v w ∧
      ∀ᵐ t ∂volume,t∈Icc v w → deriv V t≤ -δ*(m t-r)^2 := by
    intro v w hv hvw
    have hsolv := ac_filippov_after_mono a b c k η s v x m B hsol hv
    obtain ⟨_,hm,hder⟩:=hsolv.2 w hvw
    refine ⟨ac_entropy_composition m v w r hvw hm (fun t ht=>(hsolv.1 t ht.1).2),?_⟩
    filter_upwards [hder] with t ht
    intro hu
    obtain ⟨_,hmd,hB⟩:=ht hu
    have hs := hsolv.1 t hu.1
    have hmd' : HasDerivAt m (X (m t)*(η*B t)) t := by
      convert hmd using 1
      unfold X M
      ring
    have hV := entropy_derivative_along m t r _ hs.2 hmd'
    rw [show deriv V t=(m t-r)*(η*B t) from hV.deriv]
    have hB' : (m t<a → B t = inactiveB k (m t)) ∧ (a≤m t → B t ≤ inactiveB k (m t)) := by
      refine ⟨hB.1,?_⟩
      intro hma
      rcases eq_or_lt_of_le hma with he|hl
      · exact (hB.2.2 he.symm).2
      · rw [hB.2.1 hl]
        unfold activeB inactiveB
        linarith [mul_nonpos_of_nonneg_of_nonpos hs.1.1.le (sub_nonpos.mpr (hstrip t (le_trans hv hu.1)).le)]
    have hh := lower_high_cost_scalar_dissipation a b k η r (m t) (B t) hk0 hη rfl hra hB'
    unfold δ
    linarith
  have hm := ac_lyapunov_quadratic_convergence m V s r δ C 0 (mul_pos hη hk0) (by unfold C; positivity) hmb hVb hdrop
  refine ⟨?_,hm⟩
  have hf : Tendsto (fun t=>fullF a c (m t)) atTop (𝓝 (-c)) := by
    have h := (fullF_continuous a c).continuousAt.tendsto.comp hm
    rw [fullF_inactive a c r hra] at h
    exact h
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_order.mp hf).2 (-c/2) (by linarith))
  let S:=max (s+1) T
  have hsm := ac_x_smooth a b c k η s x m B hsol
  apply logit_decay_limit_zero x (fun t=>fullF a c (m t)) S (c/2) (by positivity)
  · exact fun t ht=>(hsol.1 t (by have hh:=le_trans (le_max_left (s+1) T) ht; linarith)).1
  · exact fun t ht=>hsm t (by have hh:=le_trans (le_max_left (s+1) T) ht; linarith)
  · intro t ht
    have h := hT t (le_trans (le_max_right _ _) ht)
    linarith

end
end ViramelisIV
#print axioms ViramelisIV.ac_high_cost_extinction
