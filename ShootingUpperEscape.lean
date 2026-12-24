module
public import ShootingEndpointExists
public import UpperRightComplete

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_escape_active_B_bound (a b k n x m : ℝ)
    (hab : 2*b=1+a) (hk : k<1) (hn : n=a/(2*(1-k)))
    (hx : x≤1) (hm : m≤b) :
    (1-k)*(m-n)≤activeB b k x m := by
  have he : (1-k)*n=a/2 := by rw [hn]; field_simp [show 1-k≠0 by linarith]
  unfold activeB
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hm)]

theorem shooting_escape_reaches_upper (x m : ℝ→ℝ) (s a b k n η : ℝ)
    (hab : 2*b=1+a) (hb : 0<b ∧ b<1) (hk : k<1) (hn : n=a/(2*(1-k)))
    (hn0 : 0<n ∧ n<b) (hη : 0<η)
    (hstart : n<m s)
    (hcm : Continuous m)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    ∃ t≥s,b<m t := by
  by_contra hn'
  push Not at hn'
  have hnSide : ∀ t≥s,n<m t := by
    apply positive_crossing_impossible m s n hcm hstart
    intro t ht he
    have hh := hstate t ht
    have hB : 0<activeB b k (x t) n := by
      have h := shooting_exit_threshold a b k hab hk
      rw [← hn] at h
      unfold activeB at h ⊢
      nlinarith [mul_pos (sub_pos.mpr hh.1.2) (sub_pos.mpr hn0.2)]
    refine ⟨activeMVel b η k (x t) (m t),?_,hmd t ht⟩
    rw [he,activeMVel,M]
    exact mul_pos (mul_pos hη (mul_pos hn0.1 (sub_pos.mpr (lt_trans hn0.2 hb.2)))) hB
  have hB (t : ℝ) (ht : s≤t) : 0<activeB b k (x t) (m t) :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hk) (sub_pos.mpr (hnSide t ht)))
      (shooting_escape_active_B_bound a b k n (x t) (m t) hab hk hn (hstate t ht).1.2.le (hn' t ht))
  have hmmono : ∀ t≥s,m s≤m t := by
    intro t ht
    apply path_monotone m (fun u=>activeMVel b η k (x u) (m u)) s hmd _ s t le_rfl ht
    intro u hu
    have hh := hstate u hu
    unfold activeMVel M
    exact (mul_pos (mul_pos hη (mul_pos hh.2.1 (sub_pos.mpr hh.2.2))) (hB u hu)).le
  let δ:=η*(m s*(1-b))*((1-k)*(m s-n))
  have hδ : 0<δ := mul_pos (mul_pos hη (mul_pos (hstate s le_rfl).2.1 (sub_pos.mpr hb.2))) (mul_pos (sub_pos.mpr hk) (sub_pos.mpr hstart))
  have hvel : ∀ t≥s,δ≤activeMVel b η k (x t) (m t) := by
    intro t ht
    have hM : m s*(1-b)≤M (m t) := by
      unfold M
      exact mul_le_mul (hmmono t ht) (by linarith [hn' t ht]) (sub_nonneg.mpr hb.2.le) (hstate t ht).2.1.le
    have hB' : (1-k)*(m s-n)≤activeB b k (x t) (m t) := le_trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (hmmono t ht) _) (sub_nonneg.mpr hk.le))
      (shooting_escape_active_B_bound a b k n (x t) (m t) hab hk hn (hstate t ht).1.2.le (hn' t ht))
    unfold δ activeMVel
    exact mul_le_mul (mul_le_mul_of_nonneg_left hM hη.le) hB'
      (mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hstart.le))
      (mul_nonneg hη.le (mul_nonneg (hstate t ht).2.1.le (sub_nonneg.mpr (hstate t ht).2.2.le)))
  let T:=s+2/δ
  have hsT : s≤T := le_add_of_nonneg_right (div_nonneg (by norm_num) hδ.le)
  have hh := right_deriv_lower_bound m (fun u=>activeMVel b η k (x u) (m u)) s T δ hsT hcm.continuousOn
    (fun z hz=>(hmd z hz.1.le).hasDerivWithinAt) (fun z hz=>hvel z hz.1.le)
  have he : δ*(T-s)=2 := by unfold T; field_simp [hδ.ne']; ring
  rw [he] at hh
  linarith [(hstate s le_rfl).2.1,(hstate T hsT).2.2]

theorem shooting_upper_exit_escapes (x m : ℝ→ℝ) (s a b k n η : ℝ)
    (hab : 2*b=1+a) (hb : 0<b ∧ b<1) (hk : k<1) (hn : n=a/(2*(1-k)))
    (hn0 : 0<n ∧ n<b) (hη : 0<η)
    (hstart : m s=n)
    (hcm : Continuous m)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    ∃ t>s,b<m t := by
  have hB : 0<activeB b k (x s) n := by
    have h := shooting_exit_threshold a b k hab hk
    rw [← hn] at h
    unfold activeB at h ⊢
    nlinarith [mul_pos (sub_pos.mpr (hstate s le_rfl).1.2) (sub_pos.mpr hn0.2)]
  have hvel : 0<activeMVel b η k (x s) (m s) := by
    rw [hstart,activeMVel,M]
    exact mul_pos (mul_pos hη (mul_pos hn0.1 (sub_pos.mpr (lt_trans hn0.2 hb.2)))) hB
  obtain ⟨u,hu,hu'⟩ := positive_derivative_right_of_zero (fun t=>m t-n) s (s+1) _ (by linarith) hvel
    ((hmd s le_rfl).sub_const n) (by rw [hstart,sub_self])
  obtain ⟨t,ht,ht'⟩ := shooting_escape_reaches_upper x m u a b k n η hab hb hk hn hn0 hη
    (by linarith) hcm (fun t ht=>hstate t (le_trans hu.1.le ht)) (fun t ht=>hmd t (le_trans hu.1.le ht))
  exact ⟨t,lt_of_lt_of_le hu.1 ht,ht'⟩

end
end ViramelisIV
#print axioms ViramelisIV.shooting_escape_active_B_bound
#print axioms ViramelisIV.shooting_escape_reaches_upper
#print axioms ViramelisIV.shooting_upper_exit_escapes
