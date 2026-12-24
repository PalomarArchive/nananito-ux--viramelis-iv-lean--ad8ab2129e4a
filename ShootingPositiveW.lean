module
public import ShootingEnergy

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def shootingW (b k : ℝ) (x m : ℝ→ℝ) (t : ℝ) : ℝ := shootingF b k (m t)-x t

theorem shooting_w_derivative (x m : ℝ→ℝ) (t b k H c η : ℝ)
    (hm : m t≠b)
    (hxd : HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : HasDerivAt m (shootingW b k x m t) t) :
    HasDerivAt (shootingW b k x m)
      (shootingSlope b k (m t)*shootingW b k x m t-X (x t)*shootingG b H c η (m t)) t := by
  exact ((shootingF_derivative b k (m t) hm).comp t hmd).sub hxd

theorem shooting_connection_w_positive (x m : ℝ→ℝ) (s a b l n H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b)
    (hη : 0<η) (hk : k<1/(2*b)) (hf : activeF b H c l=0)
    (hFn : shootingF b k n=1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (a≤m t ∧ m t<n))
    (hstrict : ∀ t>s,a<m t)
    (hstart : m s=a ∧ x s=shootingF b k a)
    (hxd : ∀ t≥s,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (shootingW b k x m t) t)
    (hlim : Tendsto m atTop (𝓝 n)) :
    ∀ t>s,0<shootingW b k x m t := by
  let w := shootingW b k x m
  let V:=fun t=>activeEnergy b l (shootingF b k l) η (x t) (m t)
  let w' := fun t=>shootingSlope b k (m t)*w t-X (x t)*shootingG b H c η (m t)
  have hl' : 0<l ∧ l<b := ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩
  have hstate' : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<b) := by
    intro t ht
    exact ⟨(hstate t ht).1,lt_of_lt_of_le ha.1 (hstate t ht).2.1,lt_trans (hstate t ht).2.2 hl.2⟩
  have hwd : ∀ t≥s,HasDerivAt w (w' t) t := fun t ht=>
    shooting_w_derivative x m t b k H c η (hstate' t ht).2.2.ne (hxd t ht) (hmd t ht)
  have hF := shooting_F_strictMono b k hb.1 hk
  have hFa : 0<shootingF b k a := by rw [← hstart.2]; exact (hstate s le_rfl).1.1
  have hFl : shootingF b k l<1 := by rw [← hFn]; exact hF hl' ⟨lt_trans hl'.1 hl.1,hl.2⟩ hl.1
  have hzero : ∀ t>s,w t=0 → l<m t := by
    intro t ht hw
    by_contra hn
    push Not at hn
    have hV := shooting_energy_increasing_path x m s b H c k η l hb hη hk hl' hf hstate' hxd hmd s t le_rfl ht.le
    have hxm : x t=shootingF b k (m t) := by dsimp [w,shootingW] at hw; linarith
    have hV' := shooting_nullcline_energy_decreases b H c k η a l (m t) hb hη hk
      ⟨ha.1,hstrict t ht⟩ hn hl'.2 hf hFa hFl
    rw [hstart.1,hstart.2,hxm] at hV
    linarith
  have hnegder : ∀ t>s,w t=0 → w' t<0 := by
    intro t ht hw
    have h := hstate' t ht.le
    have hg := (shooting_g_sign b H c η (m t) l hb hη h.2 hl' hf).2.1.mpr (hzero t ht hw)
    have hX : 0<X (x t) := by unfold X; exact mul_pos h.1.1 (sub_pos.mpr h.1.2)
    dsimp [w']
    rw [hw,mul_zero,zero_sub]
    exact neg_lt_zero.mpr (mul_pos hX hg)
  have hneg (t : ℝ) (ht : s<t) (hwt : w t<0) : False := by
    have hcont : ContinuousOn w (Ici t) := by
      intro u hu
      exact (hwd u (le_trans ht.le hu)).continuousAt.continuousWithinAt
    have hstay : ∀ u≥t,w u<0 := by
      intro u hu
      have hh := positive_crossing_impossible_interval (fun z=>-w z) t u 0 hu
        (hcont.neg.mono (fun z hz=>hz.1)) (by linarith) (by
          intro z hz h0
          have hz' : s<z := lt_of_lt_of_le ht hz.1
          have he : w z=0 := by linarith
          exact ⟨-w' z,neg_pos.mpr (hnegder z hz' he),(hwd z hz'.le).neg⟩)
      linarith
    have hanti : ∀ u≥t,m u≤m t := fun u hu=>path_antitone m w t
      (fun z hz=>hmd z (le_trans ht.le hz)) (fun z hz=>(hstay z hz).le) t u le_rfl hu
    have hn : n≤m t := le_of_tendsto hlim (by filter_upwards [eventually_ge_atTop t] with u hu; exact hanti u hu)
    exact (not_le_of_gt (hstate t ht.le).2.2) hn
  intro t ht
  change 0<w t
  by_contra hn
  push Not at hn
  rcases hn.eq_or_lt with he|hneg'
  · have hder := hwd t ht.le
    obtain ⟨u,hu,hu'⟩ := positive_derivative_right_of_zero (fun z=>-w z) t (t+1) (-w' t)
      (by linarith) (neg_pos.mpr (hnegder t ht he)) hder.neg (by simp [he])
    exact hneg u (lt_trans ht hu.1) (by linarith)
  · exact hneg t ht hneg'

end
end ViramelisIV
#print axioms ViramelisIV.shooting_w_derivative
#print axioms ViramelisIV.shooting_connection_w_positive
