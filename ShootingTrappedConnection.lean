module
public import ShootingConfined
public import ShootingBoundaryLimit

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_confined_x_not_zero (x m : ℝ→ℝ) (s a b n k : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a) (hn : n<b) (hk : k<1/(2*b))
    (hFa : 0<shootingF b k a) (_hFn : shootingF b k n=1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (a≤m t ∧ m t≤n))
    (hmd : ∀ t≥s,HasDerivAt m (shootingW b k x m t) t) :
    ¬ Tendsto x atTop (𝓝 0) := by
  intro hx
  let δ:=shootingF b k a/2
  have hδ : 0<δ := div_pos hFa (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_order.mp hx).2 δ hδ)
  let S:=max s T
  have hw (t : ℝ) (ht : S≤t) : δ≤shootingW b k x m t := by
    have hts := le_trans (le_max_left _ _) ht
    have hh := (hstate t hts).2
    have hF := shooting_F_strictMono b k hb.1 hk
    have hFm := hF.monotoneOn (show a∈Ioo 0 b from ⟨ha,lt_of_le_of_lt (le_trans hh.1 hh.2) hn⟩)
      (show m t∈Ioo 0 b from ⟨lt_of_lt_of_le ha hh.1,lt_of_le_of_lt hh.2 hn⟩) hh.1
    have hxt := hT t (le_trans (le_max_right _ _) ht)
    unfold δ shootingW at *
    linarith
  let U:=S+2/δ
  have hSU : S≤U := le_add_of_nonneg_right (div_nonneg (by norm_num) hδ.le)
  have hc : ContinuousOn m (Icc S U) := fun t ht=>(hmd t (le_trans (le_max_left _ _) ht.1)).continuousAt.continuousWithinAt
  have h := right_deriv_lower_bound m (shootingW b k x m) S U δ hSU hc
    (fun t ht=>(hmd t (le_trans (le_max_left _ _) ht.1.le)).hasDerivWithinAt) (fun t ht=>hw t ht.1.le)
  have he : δ*(U-S)=2 := by unfold U; field_simp [hδ.ne']; ring
  rw [he] at h
  have hh := (hstate S (le_max_left _ _)).2
  have hh' := (hstate U (le_trans (le_max_left _ _) hSU)).2
  linarith [hb.2,hn,ha,hh.1,hh'.2]

theorem shooting_confined_m_limit (x m : ℝ→ℝ) (s a b n k : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a) (han : a<n) (hn : n<b) (hk : k<1/(2*b))
    (hFn : shootingF b k n=1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (a≤m t ∧ m t≤n))
    (hmd : ∀ t≥s,HasDerivAt m (shootingW b k x m t) t)
    (hx : Tendsto x atTop (𝓝 1)) :
    Tendsto m atTop (𝓝 n) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    by_cases hya : y<a
    · filter_upwards [eventually_ge_atTop s] with t ht
      exact lt_of_lt_of_le hya (hstate t ht).2.1
    · let h:=(y+n)/2
      have hyh : y<h := by unfold h; linarith
      have hhn : h<n := by unfold h; linarith
      have hah : a<h := lt_of_le_of_lt (le_of_not_gt hya) hyh
      have hF := shooting_F_strictMono b k hb.1 hk
      have hFh : shootingF b k h<1 := by rw [← hFn]; exact hF ⟨lt_trans ha hah,lt_trans hhn hn⟩ ⟨lt_trans ha han,hn⟩ hhn
      let δ:=(1-shootingF b k h)/2
      have hδ : 0<δ := by unfold δ; linarith
      have hthr : shootingF b k h+δ<1 := by unfold δ; linarith
      obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_order.mp hx).1 (shootingF b k h+δ) hthr)
      let S:=max s T
      have hw : ∀ t≥S,m t≤h → shootingW b k x m t≤ -δ := by
        intro t ht hm
        have hts := le_trans (le_max_left _ _) ht
        have hh := (hstate t hts).2
        have hF' := hF.monotoneOn
          (show m t∈Ioo 0 b from ⟨lt_of_lt_of_le ha hh.1,lt_of_le_of_lt hh.2 hn⟩)
          (show h∈Ioo 0 b from ⟨lt_trans ha hah,lt_trans hhn hn⟩) hm
        have hxt := hT t (le_trans (le_max_right _ _) ht)
        unfold shootingW
        linarith
      filter_upwards [eventually_ge_atTop S] with t ht
      by_contra hnt
      push Not at hnt
      have hmh : m t<h := lt_of_le_of_lt hnt hyh
      have hstay : ∀ u≥t,m u<h := by
        intro u hu
        have hc : ContinuousOn (fun z=>-m z) (Icc t u) := fun z hz=>
          (hmd z (le_trans (le_max_left s T) (le_trans ht hz.1))).neg.continuousAt.continuousWithinAt
        have hcross := positive_crossing_impossible_interval (fun z=>-m z) t u (-h) hu hc
          (by linarith) (by
            intro z hz hzero
            have hh : m z=h := by linarith
            have hzS := le_trans ht hz.1
            have hv := hw z hzS hh.le
            exact ⟨-shootingW b k x m z,by linarith,(hmd z (le_trans (le_max_left s T) hzS)).neg⟩)
        linarith
      let U:=t+2/δ
      have htU : t≤U := le_add_of_nonneg_right (div_nonneg (by norm_num) hδ.le)
      have hc : ContinuousOn m (Icc t U) := fun z hz=>
        (hmd z (le_trans (le_max_left s T) (le_trans ht hz.1))).continuousAt.continuousWithinAt
      have hv := right_deriv_upper_bound m (shootingW b k x m) t U (-δ) htU hc
        (fun z hz=>(hmd z (le_trans (le_max_left s T) (le_trans ht hz.1.le))).hasDerivWithinAt)
        (fun z hz=>hw z (le_trans ht hz.1.le) (hstay z hz.1.le).le)
      have he : (-δ)*(U-t)= -2 := by unfold U; field_simp [hδ.ne']; ring
      rw [he] at hv
      have hh := (hstate t (le_trans (le_max_left _ _) ht)).2
      have hh' := (hstate U (le_trans (le_max_left _ _) (le_trans ht htU))).2
      linarith [ha,hb.2,hn,hh.2,hh'.1]
  · intro y hy
    filter_upwards [eventually_ge_atTop s] with t ht
    exact lt_of_le_of_lt (hstate t ht).2.2 hy

theorem shooting_confined_connection (x m : ℝ→ℝ) (s a b l n H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b)
    (hη : 0<η) (hk : k<1/(2*b)) (hf : activeF b H c l=0)
    (hFn : shootingF b k n=1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (a≤m t ∧ m t≤n))
    (hstart : m s=a ∧ x s=shootingF b k a)
    (hxd : ∀ t≥s,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (shootingW b k x m t) t) :
    Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 n) := by
  have hV := shooting_confined_energy_diverges x m s a b l n H c k η hb ha hl hη hk hf hFn hstate hstart hxd hmd
  have hE := shooting_confined_entropy_diverges x m s b l (shootingF b k l) η a n hb hη ha.1 hl.2
    (fun t ht=>(hstate t ht).2) hV
  have hFa : 0<shootingF b k a := by rw [← hstart.2]; exact (hstate s le_rfl).1.1
  have hF := shooting_F_strictMono b k hb.1 hk
  have hp : 0<shootingF b k l ∧ shootingF b k l<1 := by
    refine ⟨lt_trans hFa (hF ⟨ha.1,by linarith [ha.2,hl.1,hl.2]⟩
      ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩ ha.2),?_⟩
    rw [← hFn]
    exact hF ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩ ⟨lt_trans (lt_trans ha.1 ha.2) hl.1,hl.2⟩ hl.1
  have hc : ContinuousOn x (Ici s) := fun t ht=>(hxd t ht).continuousAt.continuousWithinAt
  have hx := (entropy_diverges_boundary_limit x s (shootingF b k l) hp hc (fun t ht=>(hstate t ht).1) hE).resolve_left
    (shooting_confined_x_not_zero x m s a b n k hb ha.1 hl.2 hk hFa hFn hstate hmd)
  exact ⟨hx,shooting_confined_m_limit x m s a b n k hb ha.1 (lt_trans ha.2 hl.1) hl.2 hk hFn hstate hmd hx⟩

end
end ViramelisIV
#print axioms ViramelisIV.shooting_confined_x_not_zero
#print axioms ViramelisIV.shooting_confined_m_limit
#print axioms ViramelisIV.shooting_confined_connection
