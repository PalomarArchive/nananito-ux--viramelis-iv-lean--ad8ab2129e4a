module
public import RepellingEnergy

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem lower_shooting_clock_lower_bound (a b n η m : ℝ)
    (ha : 0<a) (hb : b<1) (hn : n<b) (hη : 0<η) (hm : m∈Icc a n) :
    0<η*a*(1-n)*(b-n) ∧ η*a*(1-n)*(b-n)≤η*M m*(b-m) := by
  have hd : 0<η*a*(1-n)*(b-n) := mul_pos (mul_pos (mul_pos hη ha) (by linarith)) (sub_pos.mpr hn)
  have hM : a*(1-n)≤M m := by
    unfold M
    exact mul_le_mul hm.1 (by linarith [hm.2]) (by linarith [hn,hb]) (le_trans ha.le hm.1)
  have h1:=mul_le_mul_of_nonneg_left hM hη.le
  have h2:=mul_le_mul h1 (show b-n≤b-m by linarith [hm.2]) (sub_nonneg.mpr hn.le)
      (mul_nonneg hη.le (by unfold M; exact mul_nonneg (le_trans ha.le hm.1) (by linarith [hm.2,hn,hb])))
  exact ⟨hd,by nlinarith only [h2]⟩

theorem activeMVel_shooting (b k η x m : ℝ) (hb : 0<b) (hm : m<b) :
    activeMVel b η k x m=η*M m*(b-m)*(shootingF b k m-x) := by
  unfold activeMVel activeB shootingF shootingH
  field_simp [hb.ne',sub_ne_zero.mpr hm.ne']
  ring

theorem lower_confined_physical_x_not_zero (x m : ℝ→ℝ) (s a b n k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a) (hn : n<b) (hk : k<1/(2*b)) (hη : 0<η)
    (hFa : 0<shootingF b k a)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (a≤m t ∧ m t≤n))
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    ¬ Tendsto x atTop (𝓝 0) := by
  intro hx
  let δ:=shootingF b k a/2
  have hδ : 0<δ := div_pos hFa (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_order.mp hx).2 δ hδ)
  let S:=max s T
  let d:=η*a*(1-n)*(b-n)
  have hd : 0<d := by unfold d; exact mul_pos (mul_pos (mul_pos hη ha) (by linarith [hb.2,hn])) (sub_pos.mpr hn)
  let D:=d*δ
  have hD : 0<D := mul_pos hd hδ
  have hw (t : ℝ) (ht : S≤t) : D≤activeMVel b η k (x t) (m t) := by
    have hts := le_trans (le_max_left _ _) ht
    have hh := (hstate t hts).2
    have hF := shooting_F_strictMono b k hb.1 hk
    have hFm := hF.monotoneOn (show a∈Ioo 0 b from ⟨ha,lt_of_le_of_lt (le_trans hh.1 hh.2) hn⟩)
      (show m t∈Ioo 0 b from ⟨lt_of_lt_of_le ha hh.1,lt_of_le_of_lt hh.2 hn⟩) hh.1
    have hxt := hT t (le_trans (le_max_right _ _) ht)
    have hw' : δ≤shootingF b k (m t)-x t := by unfold δ at *; linarith
    have hClock : d≤η*M (m t)*(b-m t) := (lower_shooting_clock_lower_bound a b n η (m t) ha hb.2 hn hη hh).2
    rw [activeMVel_shooting b k η (x t) (m t) hb.1 (lt_of_le_of_lt hh.2 hn)]
    exact mul_le_mul hClock hw' hδ.le (le_trans hd.le hClock)
  let U:=S+2/D
  have hSU : S≤U := le_add_of_nonneg_right (div_nonneg (by norm_num) hD.le)
  have hc : ContinuousOn m (Icc S U) := fun t ht=>(hmd t (le_trans (le_max_left _ _) ht.1)).continuousAt.continuousWithinAt
  have h := right_deriv_lower_bound m (fun t=>activeMVel b η k (x t) (m t)) S U D hSU hc
    (fun t ht=>(hmd t (le_trans (le_max_left _ _) ht.1.le)).hasDerivWithinAt) (fun t ht=>hw t ht.1.le)
  have he : D*(U-S)=2 := by unfold U; field_simp [hD.ne']; ring
  rw [he] at h
  have hh := (hstate S (le_max_left _ _)).2
  have hh' := (hstate U (le_trans (le_max_left _ _) hSU)).2
  linarith [hb.2,hn,ha,hh.1,hh'.2]

theorem lower_confined_physical_m_limit (x m : ℝ→ℝ) (s a b n k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a) (han : a<n) (hn : n<b) (hk : k<1/(2*b)) (hη : 0<η)
    (hFn : shootingF b k n=1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (a≤m t ∧ m t≤n))
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hx : Tendsto x atTop (𝓝 1)) :
    Tendsto m atTop (𝓝 n) := by
  let d:=η*a*(1-n)*(b-n)
  have hd : 0<d := by unfold d; exact mul_pos (mul_pos (mul_pos hη ha) (by linarith [hb.2,hn])) (sub_pos.mpr hn)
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
      let D:=d*δ
      have hD : 0<D := mul_pos hd hδ
      have hthr : shootingF b k h+δ<1 := by unfold δ; linarith
      obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_order.mp hx).1 (shootingF b k h+δ) hthr)
      let S:=max s T
      have hw : ∀ t≥S,m t≤h → activeMVel b η k (x t) (m t)≤ -D := by
        intro t ht hm
        have hts := le_trans (le_max_left _ _) ht
        have hh := (hstate t hts).2
        have hF' := hF.monotoneOn
          (show m t∈Ioo 0 b from ⟨lt_of_lt_of_le ha hh.1,lt_of_le_of_lt hh.2 hn⟩)
          (show h∈Ioo 0 b from ⟨lt_trans ha hah,lt_trans hhn hn⟩) hm
        have hxt := hT t (le_trans (le_max_right _ _) ht)
        have hw' : shootingF b k (m t)-x t≤ -δ := by linarith
        have hClock : d≤η*M (m t)*(b-m t) := (lower_shooting_clock_lower_bound a b n η (m t) ha hb.2 hn hη hh).2
        rw [activeMVel_shooting b k η (x t) (m t) hb.1 (lt_of_le_of_lt hh.2 hn)]
        have h1 := mul_le_mul_of_nonneg_left hw' (le_trans hd.le hClock)
        have h2 := mul_le_mul_of_nonpos_right hClock (neg_nonpos.mpr hδ.le)
        unfold D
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
            exact ⟨-activeMVel b η k (x z) (m z),by linarith,(hmd z (le_trans (le_max_left s T) hzS)).neg⟩)
        linarith
      let U:=t+2/D
      have htU : t≤U := le_add_of_nonneg_right (div_nonneg (by norm_num) hD.le)
      have hc : ContinuousOn m (Icc t U) := fun z hz=>
        (hmd z (le_trans (le_max_left s T) (le_trans ht hz.1))).continuousAt.continuousWithinAt
      have hv := right_deriv_upper_bound m (fun z=>activeMVel b η k (x z) (m z)) t U (-D) htU hc
        (fun z hz=>(hmd z (le_trans (le_max_left s T) (le_trans ht hz.1.le))).hasDerivWithinAt)
        (fun z hz=>hw z (le_trans ht hz.1.le) (hstay z hz.1.le).le)
      have he : (-D)*(U-t)= -2 := by unfold U; field_simp [hD.ne']; ring
      rw [he] at hv
      have hh := (hstate t (le_trans (le_max_left _ _) ht)).2
      have hh' := (hstate U (le_trans (le_max_left _ _) (le_trans ht htU))).2
      linarith [ha,hb.2,hn,hh.2,hh'.1]
  · intro y hy
    filter_upwards [eventually_ge_atTop s] with t ht
    exact lt_of_le_of_lt (hstate t ht).2.2 hy

end
end ViramelisIV
#print axioms ViramelisIV.lower_shooting_clock_lower_bound
#print axioms ViramelisIV.activeMVel_shooting
#print axioms ViramelisIV.lower_confined_physical_x_not_zero
#print axioms ViramelisIV.lower_confined_physical_m_limit
