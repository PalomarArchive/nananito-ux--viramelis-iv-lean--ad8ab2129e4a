module
public import ActiveRegimes

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem upper_low_k_m_limit (x m : ℝ→ℝ) (s b η k : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hk : k≤1/2)
    (hc : Continuous m) (hs : b<m s)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    Tendsto m atTop (𝓝 1) := by
  have hd : 0<1/2-k*b := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) hb.1.le]
  have hside := active_upper_strip_invariant x m s b η k hb hη hd hc hs hmd
  have hB (t : ℝ) (ht : s≤t) : (1-m t)/2≤activeB b k (x t) (m t) := by
    have hh := hstate t ht
    unfold activeB
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hh.2.1.le,
      mul_nonneg hh.1.1.le (sub_nonneg.mpr (hside t ht).le)]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hmono : ∀ t u, s≤t → t≤u → m t≤m u := by
      intro t u ht htu
      apply path_monotone m (fun v=>activeMVel b η k (x v) (m v)) s hmd _ t u ht htu
      intro v hv
      have hh := hstate v hv
      have hB' : 0≤activeB b k (x v) (m v) := by linarith [hB v hv,hh.2.2]
      unfold activeMVel M
      exact mul_nonneg (mul_nonneg hη.le (mul_nonneg hh.2.1.le (sub_nonneg.mpr hh.2.2.le))) hB'
    have hcross : ∃ T≥s,a<m T := by
      by_contra hn
      push Not at hn
      have hm := logit_growth_limit_one m (fun t=>η*activeB b k (x t) (m t)) s (η*(1-a)/2)
        (div_pos (mul_pos hη (sub_pos.mpr ha)) (by norm_num)) (fun t ht=>(hstate t ht).2)
        (by intro t ht; convert hmd t ht using 1; unfold activeMVel X M; ring)
        (by intro t ht; nlinarith [mul_nonneg hη.le (show 0≤activeB b k (x t) (m t)-(1-a)/2 by linarith [hB t ht,hn t ht])])
      obtain ⟨T,hT⟩ := (((tendsto_order.mp hm).1 a ha).and (eventually_ge_atTop s)).exists
      exact (not_lt_of_ge (hn T hT.2)) hT.1
    obtain ⟨T,hT,hTa⟩ := hcross
    filter_upwards [eventually_ge_atTop T] with t ht
    exact lt_of_lt_of_le hTa (hmono T t hT ht)
  · intro a ha
    filter_upwards [eventually_ge_atTop s] with t ht
    exact lt_trans (hstate t ht).2.2 ha

theorem upper_low_k_extinction (x m : ℝ→ℝ) (s b η k H c : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hk : k≤1/2) (hH : H=(1-b)^2/2) (hc0 : 0<c)
    (hc : Continuous m) (hs : b<m s)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 1) := by
  have hm := upper_low_k_m_limit x m s b η k hb hη hk hc hs hstate hmd
  refine ⟨?_,hm⟩
  have hcont : Continuous (activeF b H c) := by unfold activeF; fun_prop
  have hf := (hcont.continuousAt.tendsto.comp hm)
  have he : activeF b H c 1 = -c := by rw [activeF,hH]; ring
  rw [he] at hf
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_order.mp hf).2 (-c/2) (by linarith))
  let T0 := max s T
  apply logit_decay_limit_zero x (fun t=>activeF b H c (m t)) T0 (c/2) (by positivity)
  · exact fun t ht=>(hstate t (le_trans (le_max_left _ _) ht)).1
  · exact fun t ht=>hxd t (le_trans (le_max_left _ _) ht)
  · intro t ht
    simpa only [Function.comp_apply, neg_div] using (hT t (le_trans (le_max_right _ _) ht)).le

theorem active_upper_thresholds (q c k : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hk : k<1/(2*center q)) :
    0<1/2-k*center q ∧
    (1/(2*rootU q c)<k → 0<nullcline (center q) k (rootU q c) ∧ nullcline (center q) k (rootU q c)<1) ∧
    (1/2<k → k≤1/(2*rootU q c) → activeF (center q) (height q) c (1/(2*k))≤0) := by
  obtain ⟨hal,hlb,hbu,hu⟩ := roots_order q c hq hq1.le hc hH
  have ha : 0<leftThreshold q := by unfold leftThreshold; linarith
  have hb : 0<center q := by unfold center; linarith
  have hu0 : 0<rootU q c := lt_trans hb hbu
  have hab : 2*center q=1+leftThreshold q := by unfold center leftThreshold; ring
  have hchain := exact_threshold_chain q c hq hq1 hc hH
  refine ⟨by have hh := (lt_div_iff₀ (show 0<2*center q by positivity)).mp hk; nlinarith,?_,?_⟩
  · intro hk'
    apply (upper_equilibrium_range (leftThreshold q) (center q) (rootU q c) k ha hbu hu0 hab).mpr
    exact ⟨hk',lt_trans hk hchain.2.2.2.1⟩
  · intro hk1 hk2
    have hru : rootU q c≤1/(2*k) := (le_div_iff₀ (show 0<2*k by linarith)).mpr (by
      have hh := (le_div_iff₀ (show 0<2*rootU q c by positivity)).mp hk2
      nlinarith)
    have hfu := (root_zero q c hH.le).2
    unfold activeF at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hru) (show 0≤1/(2*k)+rootU q c-2*center q by linarith)]

theorem active_upper_complete (x m : ℝ→ℝ) (s q η k c : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc0 : 0<c) (hH : c<height q)
    (hη : 0<η) (hk : k<1/(2*center q))
    (hc : Continuous m) (hs : center q<m s)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel (center q) (height q) c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel (center q) η k (x t) (m t)) t) :
    (k≤1/2 → Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 1)) ∧
    (1/2<k → k≤1/(2*rootU q c) → Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k)))) ∧
    (1/(2*rootU q c)<k → Tendsto x atTop (𝓝 (nullcline (center q) k (rootU q c))) ∧ Tendsto m atTop (𝓝 (rootU q c))) := by
  have hb : 0<center q ∧ center q<1 := by unfold center; constructor <;> linarith
  have hr : center q<rootU q c ∧ rootU q c<1 :=
    (roots_order q c hq hq1.le hc0 hH).2.2
  obtain ⟨hd,hp,hf⟩ := active_upper_thresholds q c k hq hq1 hc0 hH hk
  refine ⟨?_,?_,?_⟩
  · intro h
    exact upper_low_k_extinction x m s (center q) η k (height q) c hb hη h
      (by unfold height center; ring) hc0 hc hs hstate hxd hmd
  · intro h h'
    exact active_upper_extinction_limit x m s (center q) (height q) c η k hb hη h hd (hf h h') hc hs hstate hxd hmd
  · intro h
    exact active_upper_equilibrium_limit x m s (center q) (height q) c η k (rootU q c) hb hη hr hd
      ⟨(hp h).1.le,(hp h).2.le⟩ (root_zero q c hH.le).2 hc hs hstate hxd hmd

end
end ViramelisIV
#print axioms ViramelisIV.upper_low_k_m_limit
#print axioms ViramelisIV.upper_low_k_extinction
#print axioms ViramelisIV.active_upper_thresholds
#print axioms ViramelisIV.active_upper_complete
