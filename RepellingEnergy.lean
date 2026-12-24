module
public import ACAttractingCycle
public import ShootingTrappedConnection

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem lower_repelling_energy_growth (b H c k m r : ℝ)
    (hm : m<b) (hr : r<b) (hd : 0<1/2-k*b) :
    (-(1/2-k*b)/(2*(r-b)))*(m-r)^2 ≤
      (nullcline b k m-nullcline b k r)*(activeF b H c m-activeF b H c r) := by
  rw [active_strip_dissipation_identity b H c k m r hm.ne hr.ne]
  have h1 : 1/(m-b)≤0 := (div_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hm)).le
  have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.le (sq_nonneg (m-r))) h1
  have hne : r-b≠0 := sub_ne_zero.mpr hr.ne
  have hid : -(1/2-k*b)/(2*(r-b))*(m-r)^2=-(1/2-k*b)*(m-r)^2*(1/(r-b))/2 := by
    field_simp [hne]
  rw [hid]
  nlinarith only [h2]

theorem upper_repelling_energy_growth (b H c k m r : ℝ)
    (hm : b<m) (hr : b<r) (hd : 1/2-k*b<0) :
    (-(1/2-k*b)/(2*(r-b)))*(m-r)^2 ≤
      (nullcline b k m-nullcline b k r)*(activeF b H c m-activeF b H c r) := by
  rw [active_strip_dissipation_identity b H c k m r hm.ne' hr.ne']
  have h1 : 0≤1/(m-b) := (div_pos (by norm_num) (sub_pos.mpr hm)).le
  have h2 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hd.le (sq_nonneg (m-r))) h1
  have hne : r-b≠0 := sub_ne_zero.mpr hr.ne'
  have hid : -(1/2-k*b)/(2*(r-b))*(m-r)^2=-(1/2-k*b)*(m-r)^2*(1/(r-b))/2 := by
    field_simp [hne]
  rw [hid]
  nlinarith only [h2]

theorem active_repelling_energy_diverges (x m : ℝ→ℝ) (s b H c η k r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hr : 0<r ∧ r<1)
    (hp : 0<nullcline b k r ∧ nullcline b k r<1)
    (hf : activeF b H c r=0)
    (hs : (r<b ∧ 0<1/2-k*b ∧ ∀ t≥s,m t<b) ∨ (b<r ∧ 1/2-k*b<0 ∧ ∀ t≥s,b<m t))
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hstart : x s≠nullcline b k r ∨ m s≠r) :
    Tendsto (fun t=>activeEnergy b r (nullcline b k r) η (x t) (m t)) atTop atTop := by
  let p:=nullcline b k r
  let V:=fun t=>activeEnergy b r p η (x t) (m t)
  let W:=fun t=>(nullcline b k (m t)-p)*(activeF b H c (m t)-activeF b H c r)
  let g:=fun t=>activeMVel b η k (x t) (m t)
  let A:=fun t=>activeMAccel b H c η k (x t) (m t)
  let δ:= -(1/2-k*b)/(2*(r-b))
  have hδ : 0<δ := by
    rcases hs with h|h
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos h.2.1) (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr h.1))
    · exact div_pos (neg_pos.mpr h.2.1) (mul_pos (by norm_num) (sub_pos.mpr h.1))
  have hrne : r≠b := by rcases hs with h|h <;> linarith [h.1]
  have hmne (t : ℝ) (ht : s≤t) : m t≠b := by rcases hs with h|h <;> linarith [h.2.2 t ht]
  have hVd : ∀ t≥s,HasDerivAt V (W t) t := by
    intro t ht
    have hh := active_energy_derivative x m t b H c k η p r hb hη (hstate t ht).1 (hstate t ht).2 (hmne t ht) (hxd t ht) (hmd t ht)
    simpa only [hf,mul_zero,zero_add,V,W,p,sub_zero] using hh
  have hVgrow : ∀ t≥s,δ*(m t-r)^2≤W t := by
    intro t ht
    rcases hs with h|h
    · exact lower_repelling_energy_growth b H c k (m t) r (h.2.2 t ht) h.1 h.2.1
    · exact upper_repelling_energy_growth b H c k (m t) r (h.2.2 t ht) h.1 h.2.1
  have hVmono : ∀ t u,s≤t → t≤u → V t≤V u :=
    path_monotone V W s hVd (fun t ht=>le_trans (mul_nonneg hδ.le (sq_nonneg _)) (hVgrow t ht))
  have hstrip : (b<m s ∧ b<r) ∨ (m s<b ∧ r<b) := by
    rcases hs with h|h
    · exact Or.inr ⟨h.2.2 s le_rfl,h.1⟩
    · exact Or.inl ⟨h.2.2 s le_rfl,h.1⟩
  have hE : 0≤binaryEntropyGap p (x s) := entropy_nonnegative p (x s) ⟨hp.1.le,hp.2.le⟩ (hstate s le_rfl).1
  have hP : stripPotential b r η r≤stripPotential b r η (m s) := by
    by_cases h : m s=r
    · rw [h]
    · exact (strip_potential_strict_min b H c η (m s) r hb hη (hstate s le_rfl).2 hr hstrip h).le
  have hVstart : 0<V s := by
    rcases hstart with hx|hm
    · have h := entropy_strict_min p (x s) hp (hstate s le_rfl).1 hx
      rw [entropy_self_zero] at h
      unfold V activeEnergy
      linarith
    · have h:=strip_potential_strict_min b H c η (m s) r hb hη (hstate s le_rfl).2 hr hstrip hm
      unfold V activeEnergy
      linarith
  have hunbounded : ∀ C:ℝ,∃ t≥s,C<V t := by
    intro C
    by_contra hn
    push Not at hn
    obtain ⟨D,hD,hDb⟩:=activeMVel_bound b η k
    have hgB : ∀ t≥s,|g t|≤D := fun t ht=>hDb (x t) (m t) (hstate t ht).1.1.le (hstate t ht).1.2.le (hstate t ht).2.1.le (hstate t ht).2.2.le
    have hm := lyapunov_quadratic_convergence m (fun t=>-V t) g (fun t=>-W t)
      s r δ D (-C) hδ hD hmd (fun t ht=>(hVd t ht).neg) hgB
      (fun t ht=>neg_le_neg (hn t ht)) (fun t ht=>by linarith [hVgrow t ht])
    obtain ⟨E,hE0,hEb⟩ := activeMAccel_bound b H c η k
    have hgd : ∀ t≥s,HasDerivAt g (A t) t := fun t ht=>activeMVel_derivative x m t b H c η k (hxd t ht) (hmd t ht)
    have hAB : ∀ t≥s,|A t|≤E := fun t ht=>hEb (x t) (m t) (hstate t ht).1.1.le (hstate t ht).1.2.le (hstate t ht).2.1.le (hstate t ht).2.2.le
    have hg0 := derivative_converges_zero m g A s r E hE0 hmd hgd hAB hm
    have hrM : M r≠0 := (mul_pos hr.1 (sub_pos.mpr hr.2)).ne'
    have hηM : η*M r*(r-b)≠0 := mul_ne_zero (mul_ne_zero hη.ne' hrM) (sub_ne_zero.mpr hrne)
    have hden : Tendsto (fun t=>η*M (m t)*(m t-b)) atTop (𝓝 (η*M r*(r-b))) := by
      have hh : Continuous (fun z:ℝ=>η*M z*(z-b)) := by unfold M; fun_prop
      exact hh.continuousAt.tendsto.comp hm
    have hnul : Tendsto (fun t=>nullcline b k (m t)) atTop (𝓝 p) := by
      have hh : ContinuousAt (nullcline b k) r := by
        unfold nullcline
        exact (show ContinuousAt (fun m:ℝ=>k*m-1/2) r by fun_prop).div (by fun_prop) (sub_ne_zero.mpr hrne)
      exact hh.tendsto.comp hm
    have hx : Tendsto x atTop (𝓝 p) := by
      have hh := (hg0.div hden hηM).add hnul
      rw [zero_div,zero_add] at hh
      apply hh.congr'
      filter_upwards [eventually_ge_atTop s] with t ht
      have hM : M (m t)≠0 := (mul_pos (hstate t ht).2.1 (sub_pos.mpr (hstate t ht).2.2)).ne'
      dsimp [g,activeMVel]
      rw [activeB_factor b k (x t) (m t) (hmne t ht)]
      field_simp [hη.ne',hM,sub_ne_zero.mpr (hmne t ht)]
      ring
    have hE' := (entropy_deriv p p hp).continuousAt.tendsto.comp hx
    have hP' := (strip_potential_deriv b H c η r r hb hη.ne' hr hrne).continuousAt.tendsto.comp hm
    have hlV := (hE'.add hP').sub (tendsto_const_nhds : Tendsto (fun _ : ℝ=>stripPotential b r η r) atTop (𝓝 (stripPotential b r η r)))
    rw [entropy_self_zero,zero_add,sub_self] at hlV
    have hh : V s≤0 := ge_of_tendsto hlV (by
      filter_upwards [eventually_ge_atTop s] with t ht
      exact hVmono s t le_rfl ht)
    linarith
  apply tendsto_atTop.mpr
  intro C
  obtain ⟨t,ht,hCt⟩:=hunbounded C
  filter_upwards [eventually_ge_atTop t] with u hu
  exact le_trans hCt.le (hVmono t u ht hu)

end
end ViramelisIV
#print axioms ViramelisIV.lower_repelling_energy_growth
#print axioms ViramelisIV.upper_repelling_energy_growth
#print axioms ViramelisIV.active_repelling_energy_diverges
