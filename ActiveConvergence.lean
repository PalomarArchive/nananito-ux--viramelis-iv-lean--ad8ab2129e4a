module
public import ActiveDissipation

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem active_strip_convergence (x m : ℝ→ℝ) (s b H c η k r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hr : 0<r ∧ r<1) (hrne : r≠b)
    (hp : 0≤nullcline b k r ∧ nullcline b k r≤1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hs : (b<r ∧ 0<1/2-k*b ∧ ∀ t≥s,b<m t) ∨
       (r<b ∧ 1/2-k*b<0 ∧ ∀ t≥s,m t<b))
    (hterm : ∀ z,0<z → z<1 → (z-nullcline b k r)*activeF b H c r≤0) :
    Tendsto x atTop (𝓝 (nullcline b k r)) ∧ Tendsto m atTop (𝓝 r) := by
  let p:=nullcline b k r
  let δ:=(1/2-k*b)/(2*(r-b))
  have hδ : 0<δ := by
    rcases hs with h|h
    · exact div_pos h.2.1 (mul_pos (by norm_num) (sub_pos.mpr h.1))
    · exact div_pos_of_neg_of_neg h.2.1 (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr h.1))
  let V:=fun t=>activeEnergy b r p η (x t) (m t)
  let W:=fun t=>(x t-p)*activeF b H c r+(nullcline b k (m t)-p)*(activeF b H c (m t)-activeF b H c r)
  let g:=fun t=>activeMVel b η k (x t) (m t)
  have hstrip : ∀ t≥s,(b<m t ∧ b<r) ∨ (m t<b ∧ r<b) := by
    intro t ht
    rcases hs with hh|hh
    · exact Or.inl ⟨hh.2.2 t ht,hh.1⟩
    · exact Or.inr ⟨hh.2.2 t ht,hh.1⟩
  have hV : ∀ t≥s,HasDerivAt V (W t) t := by
    intro t ht
    have hh := hstate t ht
    have hne : m t≠b := by rcases hstrip t ht with h|h <;> linarith [h.1]
    exact active_energy_derivative x m t b H c k η p r hb hη hh.1 hh.2 hne (hxd t ht) (hmd t ht)
  have hVb : ∀ t≥s,0≤V t := by
    intro t ht
    have hh := hstate t ht
    have hW : stripPotential b r η r≤stripPotential b r η (m t) := by
      by_cases he : m t=r
      · simp [he]
      · exact (strip_potential_strict_min b H c η (m t) r hb hη hh.2 hr (hstrip t ht) he).le
    have hentropy := entropy_nonnegative p (x t) hp hh.1
    unfold V activeEnergy
    linarith
  obtain ⟨C,hC,hCb⟩ := activeMVel_bound b η k
  have hgB : ∀ t≥s,|g t|≤C := by
    intro t ht
    have hh:=hstate t ht
    exact hCb _ _ hh.1.1.le hh.1.2.le hh.2.1.le hh.2.2.le
  have hdrop : ∀ t≥s,W t≤ -δ*(m t-r)^2 := by
    intro t ht
    have h1 := hterm (x t) (hstate t ht).1.1 (hstate t ht).1.2
    have h2 : (nullcline b k (m t)-p)*(activeF b H c (m t)-activeF b H c r)≤ -δ*(m t-r)^2 := by
      rcases hs with hh|hh
      · exact active_upper_uniform_dissipation b H c k (m t) r (hh.2.2 t ht) hh.1 hh.2.1
      · exact active_lower_uniform_dissipation b H c k (m t) r (hh.2.2 t ht) hh.1 hh.2.1
    unfold W p at *
    linarith
  have hm := lyapunov_quadratic_convergence m V g W s r δ C 0 hδ hC hmd hV hgB hVb hdrop
  obtain ⟨D,hD,hDb⟩ := activeMAccel_bound b H c η k
  have hgD : ∀ t≥s,HasDerivAt g (activeMAccel b H c η k (x t) (m t)) t :=
    fun t ht=>activeMVel_derivative x m t b H c η k (hxd t ht) (hmd t ht)
  have hgDb : ∀ t≥s,|activeMAccel b H c η k (x t) (m t)|≤D := by
    intro t ht
    have hh:=hstate t ht
    exact hDb _ _ hh.1.1.le hh.1.2.le hh.2.1.le hh.2.2.le
  have hg0 := derivative_converges_zero m g (fun t=>activeMAccel b H c η k (x t) (m t)) s r D hD hmd hgD hgDb hm
  refine ⟨?_,hm⟩
  have hMr : η*M r≠0 := by unfold M; exact (mul_pos hη (mul_pos hr.1 (sub_pos.mpr hr.2))).ne'
  have hM : Tendsto (fun t=>η*M (m t)) atTop (𝓝 (η*M r)) := by
    have hc : Continuous (fun u=>η*M u) := by unfold M; fun_prop
    exact hc.continuousAt.tendsto.comp hm
  have hsplit := hg0.div hM hMr
  have hsub := hsplit.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1/2:ℝ)) atTop (𝓝 (1/2)))
  have hnum := hsub.add (hm.const_mul k)
  have hden := hm.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ=>b) atTop (𝓝 b))
  have hquot := hnum.div hden (sub_ne_zero.mpr hrne)
  have hval : (0/(η*M r)-1/2+k*r)/(r-b)=p := by
    unfold p nullcline
    simp [zero_sub]
    ring
  rw [hval] at hquot
  apply hquot.congr'
  filter_upwards [eventually_ge_atTop s] with t ht
  change (g t/(η*M (m t))-1/2+k*m t)/(m t-b)=x t
  have hh := (hstate t ht).2
  have hMn : η*M (m t)≠0 := by unfold M; exact (mul_pos hη (mul_pos hh.1 (sub_pos.mpr hh.2))).ne'
  have hne : m t≠b := by rcases hstrip t ht with h|h <;> linarith [h.1]
  dsimp [g,activeMVel]
  rw [mul_div_cancel_left₀ _ hMn]
  apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
  unfold activeB
  ring

end
end ViramelisIV
#print axioms ViramelisIV.active_strip_convergence
