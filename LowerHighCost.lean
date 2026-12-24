module
public import LowerWallConvergence

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def fullGain (a m : ℝ) : ℝ := (1-m)*max 0 (m-a)/2
def fullF (a c m : ℝ) : ℝ := fullGain a m-c

theorem fullF_inactive (a c m : ℝ) (hm : m≤a) : fullF a c m= -c := by
  unfold fullF fullGain
  rw [max_eq_left (sub_nonpos.mpr hm)]
  ring

theorem fullF_active (a b H c m : ℝ)
    (hab : 2*b=1+a) (hH : H=(1-b)^2/2) (hm : a≤m) :
    fullF a c m=activeF b H c m := by
  unfold fullF fullGain activeF
  rw [max_eq_right (sub_nonneg.mpr hm),hH]
  nlinarith [mul_self_nonneg (m-b),mul_self_nonneg (1-b),congrArg (fun z : ℝ=>z*m) hab]

theorem fullF_continuous (a c : ℝ) : Continuous (fullF a c) := by
  unfold fullF fullGain
  fun_prop

theorem lower_high_cost_scalar_dissipation (a _b k η r m Bval : ℝ)
    (hk : 0<k) (hη : 0<η) (hr : r=1/(2*k)) (hra : r≤a)
    (hB : (m<a → Bval=inactiveB k m) ∧ (a≤m → Bval≤ inactiveB k m)) :
    η*(m-r)*Bval≤ -η*k*(m-r)^2 := by
  have he : k*r=1/2 := by rw [hr]; field_simp [hk.ne']
  rcases lt_or_ge m a with h|h
  · rw [hB.1 h,inactiveB]
    nlinarith [congrArg (fun z : ℝ=>η*(m-r)*z) he]
  · have hh := mul_le_mul_of_nonneg_left (hB.2 h) (mul_nonneg hη.le (sub_nonneg.mpr (le_trans hra h)))
    unfold inactiveB at hh
    nlinarith [congrArg (fun z : ℝ=>η*(m-r)*z) he]

theorem lower_high_cost_extinction (x m Bval : ℝ→ℝ) (s a b η k c : ℝ)
    (ha : 0<a ∧ a<b) (hb : b<1) (hη : 0<η) (hk : 1/(2*a)≤k) (hc : 0<c)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<b))
    (hxd : ∀ t≥s,HasDerivAt x (X (x t)*fullF a c (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (η*M (m t)*Bval t) t)
    (hB : ∀ t≥s,(m t<a → Bval t=inactiveB k (m t)) ∧
       (a≤m t → activeB b k (x t) (m t)≤Bval t ∧ Bval t≤ inactiveB k (m t))) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k))) := by
  have hk0 : 0<k := lt_of_lt_of_le (div_pos (by norm_num) (mul_pos (by norm_num) ha.1)) hk
  let r:=1/(2*k)
  have hra : r≤a := (div_le_iff₀ (show 0<2*k by positivity)).mpr (by
    have hh := (div_le_iff₀ (show 0<2*a by linarith [ha.1])).mp hk
    nlinarith)
  have hr : 0<r ∧ r<1 := ⟨div_pos (by norm_num) (mul_pos (by norm_num) hk0),by linarith [ha.2,hb]⟩
  let V:=fun t=>binaryEntropyGap r (m t)
  let W:=fun t=>η*(m t-r)*Bval t
  let g:=fun t=>η*M (m t)*Bval t
  have hV : ∀ t≥s,HasDerivAt V (W t) t := by
    intro t ht
    have hh := (hstate t ht).2
    have hm : 0<m t ∧ m t<1 := ⟨hh.1,lt_trans hh.2 hb⟩
    have hmd' : HasDerivAt m (X (m t)*(η*Bval t)) t := by
      convert hmd t ht using 1
      unfold X M
      ring
    convert entropy_derivative_along m t r _ hm hmd' using 1
    unfold W
    ring
  have hVb : ∀ t≥s,0≤V t := by
    intro t ht
    exact entropy_nonnegative r (m t) ⟨hr.1.le,hr.2.le⟩ ⟨(hstate t ht).2.1,lt_trans (hstate t ht).2.2 hb⟩
  have hdrop : ∀ t≥s,W t≤ -(η*k)*(m t-r)^2 := by
    intro t ht
    have hh := lower_high_cost_scalar_dissipation a b k η r (m t) (Bval t) hk0 hη rfl hra
      ⟨(hB t ht).1,fun h=>((hB t ht).2 h).2⟩
    dsimp [W]; linarith
  obtain ⟨C,hC,hCb⟩ := activeMVel_bound b η k
  have hgB : ∀ t≥s, |g t|≤C := by
    intro t ht
    have hh := hstate t ht
    have hm1 : m t<1 := lt_trans hh.2.2 hb
    have h0 := hCb 0 (m t) (by norm_num) (by norm_num) hh.2.1.le hm1.le
    have h1 := hCb (x t) (m t) hh.1.1.le hh.1.2.le hh.2.1.le hm1.le
    have hM : 0≤η*M (m t) := by unfold M; exact mul_nonneg hη.le (mul_nonneg hh.2.1.le (sub_nonneg.mpr hm1.le))
    have he : activeMVel b η k 0 (m t)=η*M (m t)*inactiveB k (m t) := by unfold activeMVel activeB inactiveB; ring
    rw [he] at h0
    rcases lt_or_ge (m t) a with h|h
    · simpa only [g,(hB t ht).1 h] using h0
    · obtain ⟨hlo,hhi⟩ := (hB t ht).2 h
      have hhlo := mul_le_mul_of_nonneg_left hlo hM
      have hhhi := mul_le_mul_of_nonneg_left hhi hM
      rw [abs_le] at h0 h1 ⊢
      exact ⟨le_trans h1.1 hhlo,le_trans hhhi h0.2⟩
  have hm := lyapunov_quadratic_convergence m V g W s r (η*k) C 0 (mul_pos hη hk0) hC hmd hV hgB hVb hdrop
  refine ⟨?_,hm⟩
  have hf : Tendsto (fun t=>fullF a c (m t)) atTop (𝓝 (-c)) := by
    have h := (fullF_continuous a c).continuousAt.tendsto.comp hm
    rw [fullF_inactive a c r hra] at h
    exact h
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_order.mp hf).2 (-c/2) (by linarith))
  let S:=max s T
  apply logit_decay_limit_zero x (fun t=>fullF a c (m t)) S (c/2) (by positivity)
  · exact fun t ht=>(hstate t (le_trans (le_max_left _ _) ht)).1
  · exact fun t ht=>hxd t (le_trans (le_max_left _ _) ht)
  · intro t ht
    have h := hT t (le_trans (le_max_right _ _) ht)
    linarith

end
end ViramelisIV
#print axioms ViramelisIV.fullF_inactive
#print axioms ViramelisIV.fullF_active
#print axioms ViramelisIV.fullF_continuous
#print axioms ViramelisIV.lower_high_cost_scalar_dissipation
#print axioms ViramelisIV.lower_high_cost_extinction
