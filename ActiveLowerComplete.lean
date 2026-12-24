module
public import ActiveRegimes

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem active_lower_extinction_limit (x m : ℝ→ℝ) (s b H c η k : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hk : 1/2<k)
    (hd : 1/2-k*b<0)
    (hf : activeF b H c (1/(2*k))≤0)
    (hc : Continuous m) (hs : m s<b)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k))) := by
  let r:=1/(2*k)
  have hk2 : 0<2*k := by linarith
  have hr : 0<r ∧ r<b := ⟨div_pos (by norm_num) hk2,(div_lt_iff₀ hk2).mpr (by nlinarith)⟩
  have hp0 : nullcline b k r=0 := by
    unfold r nullcline
    have h : k*(1/(2*k))=1/2 := by field_simp [show k≠0 by linarith]
    rw [h,sub_self,zero_div]
  have h := active_strip_convergence x m s b H c η k r hb hη ⟨hr.1,lt_trans hr.2 hb.2⟩ hr.2.ne
    (by rw [hp0]; norm_num) hstate hxd hmd
    (Or.inr ⟨hr.2,hd,active_lower_strip_invariant x m s b η k hb hη hd hc hs hmd⟩)
    (by intro z hz _; rw [hp0,sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hz.le hf)
  rw [hp0] at h
  exact h

theorem active_lower_thresholds (q c k : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hk : 1/(2*center q)<k) :
    1/2<k ∧ 1/2-k*center q<0 ∧
    (k<1/(2*rootL q c) → 0<nullcline (center q) k (rootL q c) ∧ nullcline (center q) k (rootL q c)<1) ∧
    (1/(2*rootL q c)≤k → activeF (center q) (height q) c (1/(2*k))≤0) := by
  obtain ⟨hal,hlb,hbu,hu⟩ := roots_order q c hq hq1.le hc hH
  have ha : 0<leftThreshold q := by unfold leftThreshold; linarith
  have hb : 0<center q := by unfold center; linarith
  have hl0 : 0<rootL q c := lt_trans ha hal
  have hab : 2*center q=1+leftThreshold q := by unfold center leftThreshold; ring
  have hchain := exact_threshold_chain q c hq hq1 hc hH
  have hk1 : 1/2<k := lt_trans (lt_trans hchain.1 (lt_trans hchain.2.1 hchain.2.2.1)) hk
  refine ⟨hk1,by have hh := (div_lt_iff₀ (show 0<2*center q by positivity)).mp hk; nlinarith,?_,?_⟩
  · intro hk'
    apply (lower_equilibrium_range (leftThreshold q) (center q) (rootL q c) k ha hlb hl0 hab).mpr
    exact ⟨lt_trans hchain.2.2.1 hk,hk'⟩
  · intro hk2
    have hrl : 1/(2*k)≤rootL q c := (div_le_iff₀ (show 0<2*k by linarith)).mpr (by
      have hh := (div_le_iff₀ (show 0<2*rootL q c by positivity)).mp hk2
      nlinarith)
    have hfl := (root_zero q c hH.le).1
    unfold activeF at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hrl) (show 0≤2*center q-1/(2*k)-rootL q c by linarith)]

theorem active_lower_complete_smooth (x m : ℝ→ℝ) (s q η k c : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc0 : 0<c) (hH : c<height q)
    (hη : 0<η) (hk : 1/(2*center q)<k)
    (hc : Continuous m) (hs : m s<center q)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel (center q) (height q) c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel (center q) η k (x t) (m t)) t) :
    (k<1/(2*rootL q c) → Tendsto x atTop (𝓝 (nullcline (center q) k (rootL q c))) ∧ Tendsto m atTop (𝓝 (rootL q c))) ∧
    (1/(2*rootL q c)≤k → Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k)))) := by
  have hb : 0<center q ∧ center q<1 := by unfold center; constructor <;> linarith
  have hro := roots_order q c hq hq1.le hc0 hH
  have ha : 0<leftThreshold q := by unfold leftThreshold; linarith
  have hr : 0<rootL q c ∧ rootL q c<center q := ⟨lt_trans ha hro.1,hro.2.1⟩
  obtain ⟨hk1,hd,hp,hf⟩ := active_lower_thresholds q c k hq hq1 hc0 hH hk
  constructor
  · intro h
    exact active_lower_equilibrium_limit x m s (center q) (height q) c η k (rootL q c) hb hη hr hd
      ⟨(hp h).1.le,(hp h).2.le⟩ (root_zero q c hH.le).1 hc hs hstate hxd hmd
  · intro h
    exact active_lower_extinction_limit x m s (center q) (height q) c η k hb hη hk1 hd (hf h) hc hs hstate hxd hmd

end
end ViramelisIV
#print axioms ViramelisIV.active_lower_extinction_limit
#print axioms ViramelisIV.active_lower_thresholds
#print axioms ViramelisIV.active_lower_complete_smooth
