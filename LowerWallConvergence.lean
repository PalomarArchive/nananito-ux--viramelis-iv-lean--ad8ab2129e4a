module
public import CriticalWallLevels

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem lower_wall_energy_bound (b H c k a r x : ℝ)
    (har : a<r) (hrb : r<b) (hx : nullcline b k a≤x) :
    (x-nullcline b k r)*activeF b H c a ≤
      (x-nullcline b k r)*activeF b H c r+
      (nullcline b k a-nullcline b k r)*(activeF b H c a-activeF b H c r) := by
  have hf : activeF b H c a≤activeF b H c r := by
    unfold activeF
    nlinarith [mul_pos (sub_pos.mpr har) (show 0<2*b-a-r by linarith)]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (sub_nonpos.mpr hf)]

theorem lower_wall_velocity_implies_nullcline (a b k x : ℝ)
    (hab : a<b) (h : activeB b k x a≤0) :
    nullcline b k a≤x := by
  rw [activeB_factor b k x a hab.ne] at h
  by_contra hn
  push Not at hn
  have hpos := mul_pos_of_neg_of_neg (sub_neg.mpr hab) (sub_neg.mpr hn)
  linarith

theorem lower_wall_energy_derivative (x m : ℝ→ℝ) (t a b H c k η r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (ha : 0<a ∧ a<r) (hr : r<b)
    (hx : 0<x t ∧ x t<1) (hm : m t=a)
    (hxd : HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : HasDerivAt m 0 t) :
    HasDerivAt (fun z=>activeEnergy b r (nullcline b k r) η (x z) (m z))
      ((x t-nullcline b k r)*activeF b H c a) t := by
  have h1 := entropy_derivative_along x t (nullcline b k r) _ hx hxd
  have h2 := (strip_potential_deriv b H c η (m t) r hb hη.ne'
      (by rw [hm]; exact ⟨ha.1,by linarith [ha.2,hr,hb.2]⟩) (by rw [hm]; linarith [ha.2,hr])).comp t hmd
  have h := (h1.add h2).sub_const (stripPotential b r η r)
  convert h using 1
  · rfl
  · simp [hm]

theorem lower_wall_uniform_convergence (x m v : ℝ→ℝ) (s a b H c k η r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (ha : 0<a ∧ a<r) (hr : r<b)
    (hd : 1/2-k*b<0) (hp : 0≤nullcline b k r ∧ nullcline b k r≤1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (a≤m t ∧ m t<b))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (v t) t)
    (hactive : ∀ t≥s,a<m t → v t=activeMVel b η k (x t) (m t))
    (hwall : ∀ t≥s,m t=a → v t=0 ∧ activeB b k (x t) a≤0)
    (hterm : ∀ z,0<z → z<1 → (z-nullcline b k r)*activeF b H c r≤0) :
    Tendsto x atTop (𝓝 (nullcline b k r)) ∧ Tendsto m atTop (𝓝 r) := by
  let p:=nullcline b k r
  let δ:=(1/2-k*b)/(2*(r-b))
  have hδ : 0<δ := div_pos_of_neg_of_neg hd (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hr))
  let V:=fun t=>activeEnergy b r p η (x t) (m t)
  let W:=fun t=>if m t=a then (x t-p)*activeF b H c a else
    (x t-p)*activeF b H c r+(nullcline b k (m t)-p)*(activeF b H c (m t)-activeF b H c r)
  have hr' : 0<r ∧ r<1 := ⟨lt_trans ha.1 ha.2,lt_trans hr hb.2⟩
  have hstate' : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1) := by
    intro t ht
    exact ⟨(hstate t ht).1,lt_of_lt_of_le ha.1 (hstate t ht).2.1,lt_trans (hstate t ht).2.2 hb.2⟩
  have hV : ∀ t≥s,HasDerivAt V (W t) t := by
    intro t ht
    by_cases h : m t=a
    · simp only [W,ite_eq_left h]
      have hm := hmd t ht
      rw [(hwall t ht h).1] at hm
      exact lower_wall_energy_derivative x m t a b H c k η r hb hη ha hr (hstate t ht).1 h (hxd t ht) hm
    · simp only [W,ite_eq_right h]
      have hm := hmd t ht
      rw [hactive t ht (lt_of_le_of_ne (hstate t ht).2.1 (Ne.symm h))] at hm
      exact active_energy_derivative x m t b H c k η p r hb hη (hstate' t ht).1
        (hstate' t ht).2 (hstate t ht).2.2.ne (hxd t ht) hm
  have hVb : ∀ t≥s,0≤V t := by
    intro t ht
    have hh := hstate' t ht
    have hW : stripPotential b r η r≤stripPotential b r η (m t) := by
      by_cases he : m t=r
      · simp [he]
      · exact (strip_potential_strict_min b H c η (m t) r hb hη hh.2 hr' (Or.inr ⟨(hstate t ht).2.2,hr⟩) he).le
    have hentropy := entropy_nonnegative p (x t) hp hh.1
    unfold V activeEnergy
    linarith
  obtain ⟨C,hC,hCb⟩ := activeMVel_bound b η k
  have hvB : ∀ t≥s,|v t|≤C := by
    intro t ht
    have hh:=hstate' t ht
    by_cases he : m t=a
    · rw [(hwall t ht he).1,abs_zero]; exact hC
    · rw [hactive t ht (lt_of_le_of_ne (hstate t ht).2.1 (Ne.symm he))]
      exact hCb _ _ hh.1.1.le hh.1.2.le hh.2.1.le hh.2.2.le
  have hdrop : ∀ t≥s,W t≤ -δ*(m t-r)^2 := by
    intro t ht
    have h1 := hterm (x t) (hstate t ht).1.1 (hstate t ht).1.2
    have h2 := active_lower_uniform_dissipation b H c k (m t) r (hstate t ht).2.2 hr hd
    by_cases he : m t=a
    · have h3 := lower_wall_energy_bound b H c k a r (x t) ha.2 hr
        (lower_wall_velocity_implies_nullcline a b k (x t) (lt_trans ha.2 hr) (hwall t ht he).2)
      simp only [W,ite_eq_left he,p,δ]
      rw [he] at h2
      rw [he]
      linarith
    · simp only [W,ite_eq_right he,p,δ]
      linarith
  have hm := lyapunov_quadratic_convergence m V v W s r δ C 0 hδ hC hmd hV hvB hVb hdrop
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_order.mp hm).1 a ha.2)
  let S:=max s T
  have htail : ∀ t≥S,s≤t := fun t ht=>le_trans (le_max_left _ _) ht
  exact active_strip_convergence x m S b H c η k r hb hη hr' hr.ne hp
    (fun t ht=>hstate' t (htail t ht)) (fun t ht=>hxd t (htail t ht))
    (by intro t ht; have h := hmd t (htail t ht); rw [hactive t (htail t ht) (hT t (le_trans (le_max_right _ _) ht))] at h; exact h)
    (Or.inr ⟨hr,hd,fun t ht=>(hstate t (htail t ht)).2.2⟩) hterm

end
end ViramelisIV
#print axioms ViramelisIV.lower_wall_energy_bound
#print axioms ViramelisIV.lower_wall_velocity_implies_nullcline
#print axioms ViramelisIV.lower_wall_energy_derivative
#print axioms ViramelisIV.lower_wall_uniform_convergence
