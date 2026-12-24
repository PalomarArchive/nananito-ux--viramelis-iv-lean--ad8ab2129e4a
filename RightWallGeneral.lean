module
public import RightWallConvergence

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem lower_wall_right_convergence_general (x m v : ℝ→ℝ) (s a b H c k η r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (ha : 0<a ∧ a<r) (hr : r<b)
    (hd : 1/2-k*b<0) (hp : 0≤nullcline b k r ∧ nullcline b k r≤1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (a≤m t ∧ m t<b))
    (hcx : Continuous x) (hcm : Continuous m)
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivWithinAt m (v t) (Ioi t) t)
    (hactive : ∀ t≥s,a<m t → v t=activeMVel b η k (x t) (m t))
    (hwall : ∀ t≥s,m t=a → v t=activeMVel b η k (x t) (m t) ∨ (v t=0 ∧ activeB b k (x t) a≤0))
    (hterm : ∀ z,0<z → z<1 → (z-nullcline b k r)*activeF b H c r≤0) :
    Tendsto x atTop (𝓝 (nullcline b k r)) ∧ Tendsto m atTop (𝓝 r) := by
  let p:=nullcline b k r
  let δ:=(1/2-k*b)/(2*(r-b))
  have hδ : 0<δ := div_pos_of_neg_of_neg hd (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hr))
  let V:=fun t=>activeEnergy b r p η (x t) (m t)
  let W:=fun t=>if v t=activeMVel b η k (x t) (m t) then
    (x t-p)*activeF b H c r+(nullcline b k (m t)-p)*(activeF b H c (m t)-activeF b H c r)
    else (x t-p)*activeF b H c a
  have hw (t : ℝ) (ht : s≤t) (hn : v t≠activeMVel b η k (x t) (m t)) : m t=a ∧ v t=0 ∧ activeB b k (x t) a≤0 := by
    have he : m t=a := by
      by_contra he
      exact hn (hactive t ht (lt_of_le_of_ne (hstate t ht).2.1 (Ne.symm he)))
    exact ⟨he,(hwall t ht he).resolve_left hn⟩
  have hr' : 0<r ∧ r<1 := ⟨lt_trans ha.1 ha.2,lt_trans hr hb.2⟩
  have hstate' : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1) := by
    intro t ht
    exact ⟨(hstate t ht).1,lt_of_lt_of_le ha.1 (hstate t ht).2.1,lt_trans (hstate t ht).2.2 hb.2⟩
  have hV : ∀ t≥s,HasDerivWithinAt V (W t) (Ioi t) t := by
    intro t ht
    by_cases h : v t=activeMVel b η k (x t) (m t)
    · simp only [W,ite_eq_left h]
      have hm := hmd t ht
      rw [h] at hm
      exact right_active_energy_derivative x m t b H c k η p r hb hη (hstate' t ht).1
        (hstate' t ht).2 (hstate t ht).2.2.ne (hxd t ht).hasDerivWithinAt hm
    · simp only [W,ite_eq_right h]
      have hm := hmd t ht
      rw [(hw t ht h).2.1] at hm
      exact right_wall_energy_derivative x m t a b H c k η r hb hη ha hr (hstate t ht).1 (hw t ht h).1 (hxd t ht).hasDerivWithinAt hm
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
    by_cases he : v t=activeMVel b η k (x t) (m t)
    · rw [he]
      exact hCb _ _ hh.1.1.le hh.1.2.le hh.2.1.le hh.2.2.le
    · rw [(hw t ht he).2.1,abs_zero]; exact hC
  have hdrop : ∀ t≥s,W t≤ -δ*(m t-r)^2 := by
    intro t ht
    have h1 := hterm (x t) (hstate t ht).1.1 (hstate t ht).1.2
    have h2 := active_lower_uniform_dissipation b H c k (m t) r (hstate t ht).2.2 hr hd
    by_cases he : v t=activeMVel b η k (x t) (m t)
    · simp only [W,ite_eq_left he,p,δ]
      linarith
    · have h3 := lower_wall_energy_bound b H c k a r (x t) ha.2 hr
        (lower_wall_velocity_implies_nullcline a b k (x t) (lt_trans ha.2 hr) (hw t ht he).2.2)
      simp only [W,ite_eq_right he,p,δ]
      rw [(hw t ht he).1] at h2
      rw [(hw t ht he).1]
      linarith
  have hVcont : ContinuousOn V (Ici s) := by
    intro t ht
    have hh := hstate' t ht
    have h1 := (entropy_deriv p (x t) hh.1).continuousAt.comp hcx.continuousAt
    have h2 := (strip_potential_deriv b H c η (m t) r hb hη.ne' hh.2 (hstate t ht).2.2.ne).continuousAt.comp hcm.continuousAt
    exact ((h1.add h2).sub continuousAt_const).continuousWithinAt
  have hm := right_lyapunov_quadratic_convergence m V v W s r δ C 0 hδ hC hcm.continuousOn hVcont hmd hV hvB hVb hdrop
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_order.mp hm).1 a ha.2)
  let S0:=max s T
  let S:=S0+1
  have htail : ∀ t≥S,s≤t := by intro t ht; exact le_trans (le_max_left s T) (by linarith)
  have hcVel : Continuous (fun t=>activeMVel b η k (x t) (m t)) := by
    unfold activeMVel M activeB
    fun_prop
  have hmdfull : ∀ t≥S,HasDerivAt m (activeMVel b η k (x t) (m t)) t := by
    intro t ht
    apply right_deriv_continuous_upgrade m (fun u=>activeMVel b η k (x u) (m u)) S0 t (by linarith) hcm.continuousOn hcVel
    intro u hu
    have hus : s≤u := le_trans (le_max_left _ _) hu.le
    have huT : T≤u := le_trans (le_max_right _ _) hu.le
    have h := hmd u hus
    rw [hactive u hus (hT u huT)] at h
    exact h
  exact active_strip_convergence x m S b H c η k r hb hη hr' hr.ne hp
    (fun t ht=>hstate' t (htail t ht)) (fun t ht=>hxd t (htail t ht))
    hmdfull
    (Or.inr ⟨hr,hd,fun t ht=>(hstate t (htail t ht)).2.2⟩) hterm

end
end ViramelisIV
#print axioms ViramelisIV.lower_wall_right_convergence_general
