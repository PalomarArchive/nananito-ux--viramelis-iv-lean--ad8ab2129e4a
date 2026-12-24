module
public import ShootingGrowth
public import ShootingPositiveW

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_F_unit_bounds (b k a n m : ℝ)
    (hb : 0<b) (hk : k<1/(2*b)) (ha : 0<a) (hn : n<b)
    (hm : a≤m ∧ m≤n) (hFa : 0<shootingF b k a) (hFn : shootingF b k n=1) :
    0<shootingF b k m ∧ shootingF b k m≤1 := by
  have hF := shooting_F_strictMono b k hb hk
  have ha' : a∈Ioo 0 b := ⟨ha,lt_of_le_of_lt (le_trans hm.1 hm.2) hn⟩
  have hn' : n∈Ioo 0 b := ⟨lt_of_lt_of_le ha (le_trans hm.1 hm.2),hn⟩
  have hm' : m∈Ioo 0 b := ⟨lt_of_lt_of_le ha hm.1,lt_of_le_of_lt hm.2 hn⟩
  exact ⟨lt_of_lt_of_le hFa (hF.monotoneOn ha' hm' hm.1),by rw [← hFn]; exact hF.monotoneOn hm' hn' hm.2⟩

theorem shooting_confined_energy_diverges (x m : ℝ→ℝ) (s a b l n H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b)
    (hη : 0<η) (hk : k<1/(2*b)) (hf : activeF b H c l=0)
    (hFn : shootingF b k n=1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (a≤m t ∧ m t≤n))
    (hstart : m s=a ∧ x s=shootingF b k a)
    (hxd : ∀ t≥s,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (shootingW b k x m t) t) :
    Tendsto (fun t=>activeEnergy b l (shootingF b k l) η (x t) (m t)) atTop atTop := by
  let p:=shootingF b k l
  let V:=fun t=>activeEnergy b l p η (x t) (m t)
  let V' := fun t=>(shootingF b k (m t)-p)*shootingG b H c η (m t)
  let w:=shootingW b k x m
  let w' := fun t=>shootingSlope b k (m t)*w t-X (x t)*shootingG b H c η (m t)
  let δ:=(1/(2*b)-k)/(2*η*b)
  have hδ : 0<δ := div_pos (sub_pos.mpr hk) (mul_pos (mul_pos (by norm_num) hη) hb.1)
  have hl' : 0<l ∧ l<b := ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩
  have hFa : 0<shootingF b k a := by rw [← hstart.2]; exact (hstate s le_rfl).1.1
  have hF := shooting_F_strictMono b k hb.1 hk
  have hp : 0<p ∧ p<1 := by
    refine ⟨lt_trans hFa (hF ⟨ha.1,lt_trans ha.2 hl'.2⟩ hl' ha.2),?_⟩
    unfold p
    rw [← hFn]
    exact hF hl' ⟨lt_trans hl'.1 hl.1,hl.2⟩ hl.1
  have hstate' : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<b) := by
    intro t ht
    exact ⟨(hstate t ht).1,lt_of_lt_of_le ha.1 (hstate t ht).2.1,lt_of_le_of_lt (hstate t ht).2.2 hl.2⟩
  have hVd : ∀ t≥s,HasDerivAt V (V' t) t := fun t ht=>
    shooting_energy_derivative_rescaled x m t b H c k η l hb hη hf (hstate' t ht).1 (hstate' t ht).2 (hxd t ht) (hmd t ht)
  have hVgrow : ∀ t≥s,δ*(m t-l)^2≤V' t := fun t ht=>
    shooting_uniform_energy_growth b H c k η (m t) l hb (hstate' t ht).2 hl' hη hk hf
  have hVmono : ∀ t u,s≤t → t≤u → V t≤V u :=
    path_monotone V V' s hVd (fun t ht=>le_trans (mul_nonneg hδ.le (sq_nonneg _)) (hVgrow t ht))
  have hVstart : 0<V s := by
    have hh := entropy_nonnegative p (x s) ⟨hp.1.le,hp.2.le⟩ (hstate s le_rfl).1
    have hP := strip_potential_strict_min b H c η a l hb hη
      ⟨ha.1,lt_trans (lt_trans ha.2 hl'.2) hb.2⟩ ⟨hl'.1,lt_trans hl'.2 hb.2⟩
      (Or.inr ⟨lt_trans ha.2 hl'.2,hl'.2⟩) ha.2.ne
    unfold V activeEnergy
    rw [hstart.1]
    linarith
  have hunbounded : ∀ C:ℝ,∃ t≥s,C<V t := by
    intro C
    by_contra hn
    push Not at hn
    have hwB : ∀ t≥s,|w t|≤1 := by
      intro t ht
      have hh := hstate t ht
      have hF' := shooting_F_unit_bounds b k a n (m t) hb.1 hk ha.1 hl.2 hh.2 hFa hFn
      unfold w shootingW
      exact abs_le.mpr ⟨by linarith [hh.1.2,hF'.1],by linarith [hh.1.1,hF'.2]⟩
    have hm := lyapunov_quadratic_convergence m (fun t=>-V t) w (fun t=>-V' t)
      s l δ 1 (-C) hδ (by norm_num) hmd (fun t ht=>(hVd t ht).neg) hwB
      (fun t ht=>neg_le_neg (hn t ht)) (fun t ht=>by linarith [hVgrow t ht])
    obtain ⟨D,hD,hDb⟩ := shooting_w_derivative_bound b H c k η a n hb ha.1 hl.2 hη
    have hwd : ∀ t≥s,HasDerivAt w (w' t) t := fun t ht=>
      shooting_w_derivative x m t b k H c η (hstate' t ht).2.2.ne (hxd t ht) (hmd t ht)
    have hwDb : ∀ t≥s,|w' t|≤D := by
      intro t ht
      have hh := hstate t ht
      exact hDb (x t) ⟨hh.1.1.le,hh.1.2.le⟩ (m t) hh.2
    have hw0 := derivative_converges_zero m w w' s l D hD hmd hwd hwDb hm
    have hFm := (shootingF_derivative b k l hl'.2.ne).continuousAt.tendsto.comp hm
    have hx : Tendsto x atTop (𝓝 p) := by
      have hh := hFm.sub hw0
      rw [sub_zero] at hh
      apply hh.congr'
      filter_upwards [eventually_ge_atTop s] with t ht
      dsimp [w,shootingW]
      ring
    have hE := (entropy_deriv p p hp).continuousAt.tendsto.comp hx
    have hP := (strip_potential_deriv b H c η l l hb hη.ne' ⟨hl'.1,lt_trans hl'.2 hb.2⟩ hl'.2.ne).continuousAt.tendsto.comp hm
    have hlV := (hE.add hP).sub (tendsto_const_nhds : Tendsto (fun _ : ℝ=>stripPotential b l η l) atTop (𝓝 (stripPotential b l η l)))
    rw [entropy_self_zero,zero_add,sub_self] at hlV
    have hh : V s≤0 := ge_of_tendsto hlV (by
      filter_upwards [eventually_ge_atTop s] with t ht
      exact hVmono s t le_rfl ht)
    linarith
  apply tendsto_atTop.mpr
  intro C
  obtain ⟨t,ht,hCt⟩ := hunbounded C
  filter_upwards [eventually_ge_atTop t] with u hu
  exact le_trans hCt.le (hVmono t u ht hu)

end
end ViramelisIV
#print axioms ViramelisIV.shooting_F_unit_bounds
#print axioms ViramelisIV.shooting_confined_energy_diverges
