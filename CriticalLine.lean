module
public import WallRule

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem critical_active_velocity (b η k x m : ℝ) (hd : 1/2-k*b=0) :
    activeMVel b η k x m=η*M m*(x-k)*(m-b) := by
  unfold activeMVel activeB
  linear_combination η*M m*hd

theorem critical_active_center_sides (x m : ℝ→ℝ) (s b η k : ℝ)
    (hη : 0<η) (hk : 0≤k ∧ k≤1) (hd : 1/2-k*b=0)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    (∀ t≥s,m s=b → m t=b) ∧ (∀ t≥s,m s≠b → m t≠b) := by
  have hcoef : ∀ t≥s,-1≤M (m t)*(x t-k) ∧ M (m t)*(x t-k)≤1 := by
    intro t ht
    have hh := hstate t ht
    have hM : 0≤M (m t) ∧ M (m t)≤1 := by
      unfold M
      exact ⟨mul_nonneg hh.2.1.le (sub_nonneg.mpr hh.2.2.le),by nlinarith [sq_nonneg (m t-1/2)]⟩
    constructor
    · nlinarith [mul_nonneg hM.1 (show 0≤x t-k+1 by linarith [hh.1.1,hk.2])]
    · nlinarith [mul_nonneg hM.1 (show 0≤1-x t+k by linarith [hh.1.2,hk.1])]
  have hsq : ∀ t≥s,HasDerivAt (fun z=>(m z-b)^2)
      (2*η*M (m t)*(x t-k)*(m t-b)^2) t := by
    intro t ht
    convert ((hmd t ht).sub_const b).pow 2 using 1
    rw [critical_active_velocity b η k (x t) (m t) hd]
    ring
  have hmneg : ∀ t≥s,HasDerivAt (fun z=>Real.exp (-2*η*z)*(m z-b)^2)
      (Real.exp (-2*η*t)*(2*η*(M (m t)*(x t-k)-1)*(m t-b)^2)) t := by
    intro t ht
    convert (((hasDerivAt_id t).const_mul (-2*η)).exp.mul (hsq t ht)) using 1
    · funext z; simp
    · simp only [id_eq]; ring
  have hmpos : ∀ t≥s,HasDerivAt (fun z=>Real.exp (2*η*z)*(m z-b)^2)
      (Real.exp (2*η*t)*(2*η*(M (m t)*(x t-k)+1)*(m t-b)^2)) t := by
    intro t ht
    convert (((hasDerivAt_id t).const_mul (2*η)).exp.mul (hsq t ht)) using 1
    · funext z; simp
    · simp only [id_eq]; ring
  constructor
  · intro t ht hs
    have h := path_antitone _ _ s hmneg (by
      intro u hu
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr (hcoef u hu).2)) (sq_nonneg _))) s t le_rfl ht
    rw [hs,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at h
    by_contra hn
    exact (not_le_of_gt (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))) h
  · intro t ht hs hm
    have h := path_monotone _ _ s hmpos (by
      intro u hu
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (by positivity) (by linarith [(hcoef u hu).1])) (sq_nonneg _))) s t le_rfl ht
    rw [hm,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at h
    exact (not_le_of_gt (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hs)))) h

theorem critical_active_center_limit (x m : ℝ→ℝ) (s b H c η k : ℝ)
    (hη : 0<η) (hk : 0≤k ∧ k≤1) (hd : 1/2-k*b=0) (hH : c<H)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hs : m s=b) :
    Tendsto x atTop (𝓝 1) ∧ ∀ t≥s,m t=b := by
  have hm := fun t ht=>(critical_active_center_sides x m s b η k hη hk hd hstate hmd).1 t ht hs
  refine ⟨?_,hm⟩
  apply logit_growth_limit_one x (fun _=>H-c) s (H-c) (sub_pos.mpr hH) (fun t ht=>(hstate t ht).1)
  · intro t ht
    have hh := hxd t ht
    simpa [activeXVel,hm t ht,activeF] using hh
  · intro t ht; rfl

theorem critical_upper_boundary_directions (b H c η k x m : ℝ)
    (hb : 0<b ∧ b<1) (hk : 0<k ∧ k<1) (hd : 1/2-k*b=0)
    (hη : 0<η) (hc : 0<c ∧ c<H) (hH : H=(1-b)^2/2)
    (hx : 0<x ∧ x<1) (hm : b<m ∧ m<1) :
    0<activeXVel b H c x b ∧ 0<activeMVel b η k 1 m ∧
    activeXVel b H c x 1<0 ∧ activeMVel b η k 0 m<0 := by
  have hX : 0<X x := by unfold X; exact mul_pos hx.1 (sub_pos.mpr hx.2)
  have hM : 0<M m := by unfold M; exact mul_pos (lt_trans hb.1 hm.1) (sub_pos.mpr hm.2)
  refine ⟨?_,?_,?_,?_⟩
  · unfold activeXVel activeF
    simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_div,sub_zero]
    exact mul_pos hX (sub_pos.mpr hc.2)
  · rw [critical_active_velocity b η k 1 m hd]
    exact mul_pos (mul_pos (mul_pos hη hM) (sub_pos.mpr hk.2)) (sub_pos.mpr hm.1)
  · unfold activeXVel activeF
    rw [hH,sub_self]
    exact mul_neg_of_pos_of_neg hX (by linarith [hc.1])
  · rw [critical_active_velocity b η k 0 m hd]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hη hM) (by linarith [hk.1])) (sub_pos.mpr hm.1)

end
end ViramelisIV
#print axioms ViramelisIV.critical_active_velocity
#print axioms ViramelisIV.critical_active_center_sides
#print axioms ViramelisIV.critical_active_center_limit
#print axioms ViramelisIV.critical_upper_boundary_directions
