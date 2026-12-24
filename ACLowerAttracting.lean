module
public import ACLyapunov

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_lower_wall_convergence (x m B : ℝ→ℝ) (s a b H c k η r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (ha : 0<a ∧ a<r) (hr : r<b)
    (hab : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hd : 1/2-k*b<0) (hp : 0≤nullcline b k r ∧ nullcline b k r≤1)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hstrip : ∀ t≥s,a≤m t ∧ m t<b)
    (hterm : ∀ z,0<z → z<1 → (z-nullcline b k r)*activeF b H c r≤0) :
    Tendsto x atTop (𝓝 (nullcline b k r)) ∧ Tendsto m atTop (𝓝 r) := by
  let p:=nullcline b k r
  let δ:=(1/2-k*b)/(2*(r-b))
  have hδ : 0<δ := div_pos_of_neg_of_neg hd (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hr))
  let V:=fun t=>activeEnergy b r p η (x t) (m t)
  let C:=η*(2+|k|)
  have hC : 0≤C := by unfold C; positivity
  have hr' : 0<r ∧ r<1 := ⟨lt_trans ha.1 ha.2,lt_trans hr hb.2⟩
  have hVb : ∀ t≥s,0≤V t := by
    intro t ht
    have hh := hsol.1 t ht
    have hm := hstrip t ht
    have hW : stripPotential b r η r≤stripPotential b r η (m t) := by
      by_cases he : m t=r
      · simp [he]
      · exact (strip_potential_strict_min b H c η (m t) r hb hη hh.2 hr' (Or.inr ⟨hm.2,hr⟩) he).le
    have hentropy := entropy_nonnegative p (x t) hp hh.1
    unfold V activeEnergy
    linarith
  have hmb : ∀ t u,s≤t → t≤u → |m u-m t|≤C*(u-t) := by
    intro t u ht htu
    exact (ac_filippov_speed_bound a b c k η t x m B ha.1 hb hη
      (ac_filippov_after_mono a b c k η s t x m B hsol ht) u htu).2
  have hdrop : ∀ v w,s≤v → v≤w → AbsolutelyContinuousOnInterval V v w ∧
      ∀ᵐ t ∂volume,t∈Icc v w → deriv V t≤ -δ*(m t-r)^2 := by
    intro v w hv hvw
    have hsolv := ac_filippov_after_mono a b c k η s v x m B hsol hv
    obtain ⟨hx,hm,hder⟩:=hsolv.2 w hvw
    have hstate (t : ℝ) (ht : t∈Icc v w) : (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<b) :=
      ⟨(hsolv.1 t ht.1).1,(hsolv.1 t ht.1).2.1,(hstrip t (le_trans hv ht.1)).2⟩
    refine ⟨ac_lower_energy x m v w b r p η hb hη hvw hx hm hstate,?_⟩
    have hWall := ac_wall_derivative_zero a b c k η v w x m B hvw hη hsolv (fun t ht=>(hstrip t (le_trans hv ht)).1)
    filter_upwards [hder,hWall] with t ht ht'
    intro htS
    obtain ⟨hxd,hmd,hB⟩:=ht htS
    have hts := le_trans hv htS.1
    have hs := hstate t htS
    have hms := hstrip t hts
    have hxmod : HasDerivAt x (activeXVel b H c (x t) (m t)) t := by
      rw [fullF_active a b H c (m t) hab hH hms.1] at hxd
      exact hxd
    have hterm' := hterm (x t) hs.1.1 hs.1.2
    have h2 := active_lower_uniform_dissipation b H c k (m t) r hms.2 hr hd
    rcases eq_or_lt_of_le hms.1 with hwall|hactive
    · have hwall' : m t=a := hwall.symm
      obtain ⟨hm0,hB0,hA⟩:=ht' htS hwall'
      have hmd0 : HasDerivAt m 0 t := by rw [←hm0,hmd.deriv]; exact hmd
      have hh := lower_wall_energy_derivative x m t a b H c k η r hb hη ha hr hs.1 hwall' hxmod hmd0
      have h3 := lower_wall_energy_bound b H c k a r (x t) ha.2 hr
        (lower_wall_velocity_implies_nullcline a b k (x t) (lt_trans ha.2 hr) hA)
      change deriv (fun z=>activeEnergy b r p η (x z) (m z)) t≤_ 
      rw [hh.deriv,hwall']
      rw [hwall'] at h2
      unfold δ
      linarith
    · have hmd' : HasDerivAt m (activeMVel b η k (x t) (m t)) t := by
        rw [hB.2.1 hactive] at hmd
        exact hmd
      have hh := active_energy_derivative x m t b H c k η p r hb hη hs.1
        ⟨hs.2.1,lt_trans hs.2.2 hb.2⟩ hms.2.ne hxmod hmd'
      unfold V
      rw [hh.deriv]
      unfold δ p
      linarith
  have hm := ac_lyapunov_quadratic_convergence m V s r δ C 0 hδ hC hmb hVb hdrop
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_order.mp hm).1 a ha.2)
  let S0:=max s T
  let S:=S0+1
  have hs0 : s≤S0 := le_max_left _ _
  have htail (t : ℝ) (ht : S≤t) : s≤t := le_trans hs0 (by unfold S at ht; linarith)
  have hsol0 := ac_filippov_after_mono a b c k η s S0 x m B hsol hs0
  have hnowall : ∀ t≥S0,a<m t := fun t ht=>hT t (le_trans (le_max_right _ _) ht)
  have hsm := ac_no_wall_smooth x m B S0 a b H c k η hab hH hsol0 hnowall
  have hfull (t : ℝ) (ht : S≤t) : S0<t := by unfold S at ht; linarith
  exact active_strip_convergence x m S b H c η k r hb hη hr' hr.ne hp
    (fun t ht=>hsol.1 t (htail t ht)) (fun t ht=>(hsm t (hfull t ht)).1) (fun t ht=>(hsm t (hfull t ht)).2)
    (Or.inr ⟨hr,hd,fun t ht=>(hstrip t (htail t ht)).2⟩) hterm

end
end ViramelisIV
#print axioms ViramelisIV.ac_lower_wall_convergence
