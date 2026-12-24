module
public import CriticalLowerHighCompact
public import RotatingAnyPhase

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem critical_active_lower_high_must_contact (x m : ℝ→ℝ) (s a b l H c k η V : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c l=0)
    (hstart : m s<b ∧ activeEnergy b l k η (x s) (m s)=V)
    (hV : stripPotential b l η a-stripPotential b l η l<V)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hcx : Continuous x) (hcm : Continuous m) :
    ∃ t≥s,m t<a := by
  by_contra hn
  push Not at hn
  have hV0 : 0<V := lt_trans (critical_wall_level_positive a b l η hb hη ha hl) hV
  obtain ⟨n,d,hnl,hnb,hpos,hcompact,henergy⟩ :=
    critical_active_lower_high_energy_compact x m s a b l H c k η V hb ha hl hk hη hd hf hstart hV0 hn hstate hxd hmd hcm
  let u:=fun t=>x t-k
  let v:=fun t=>m t-l
  let A:=fun t=>X (x t)*(2*b-m t-l)/2
  let B:=fun t=>η*M (m t)*(b-m t)
  let δ:=min (d*(b-l)/2) (η*a*(1-n)*(b-n))
  have hδ : 0<δ := lt_min (div_pos (mul_pos hpos (sub_pos.mpr hl)) (by norm_num))
    (mul_pos (mul_pos (mul_pos hη ha.1) (sub_pos.mpr (lt_trans hnb hb.2))) (sub_pos.mpr hnb))
  have hA : ∀ t≥s,δ≤A t := by
    intro t ht
    have hh := hcompact t ht
    have hm : b-l≤2*b-m t-l := by linarith [hh.2.1,hnb]
    have h1 := mul_le_mul hh.2.2 hm (by linarith [hl]) (le_trans hpos.le hh.2.2)
    exact le_trans (min_le_left _ _) (by unfold A; linarith)
  have hB : ∀ t≥s,δ≤B t := by
    intro t ht
    have hh := hcompact t ht
    have hm : a*(1-n)≤M (m t) := by
      unfold M
      exact mul_le_mul hh.1 (by linarith [hh.2.1]) (by linarith [hnb,hb.2]) (le_trans ha.1.le hh.1)
    have h1 : η*(a*(1-n))≤η*M (m t) := mul_le_mul_of_nonneg_left hm hη.le
    have h2 := mul_le_mul h1 (show b-n≤b-m t by linarith [hh.2.1]) (sub_nonneg.mpr hnb.le)
      (mul_nonneg hη.le (by unfold M; exact mul_nonneg (hstate t ht).2.1.le (sub_nonneg.mpr (hstate t ht).2.2.le)))
    exact le_trans (min_le_right _ _) (by unfold B; nlinarith only [h2])
  have hud : ∀ t≥s,HasDerivAt u (A t*v t) t := by
    intro t ht
    convert (hxd t ht).sub_const k using 1
    unfold A v activeXVel activeF at *
    have h := congrArg (fun w:ℝ=>X (x t)*w) hf
    linarith only [h,show X (x t)*(2*b-m t-l)/2*(m t-l) =
      X (x t)*(H-(m t-b)^2/2-c)-X (x t)*(H-(l-b)^2/2-c) by ring]
  have hvd : ∀ t≥s,HasDerivAt v (-B t*u t) t := by
    intro t ht
    convert (hmd t ht).sub_const l using 1
    unfold B u activeMVel activeB
    have h:=congrArg (fun w:ℝ=>η*M (m t)*w) hd
    linarith only [h,show -(η*M (m t)*(b-m t))*(x t-k)=
      η*M (m t)*(1/2-k*m t+x t*(m t-b))-η*M (m t)*(1/2-k*b) by ring]
  have hbound : ∀ t≥s,|u t|≤1 ∧ |v t|≤1 := by
    intro t ht
    have hh := hstate t ht
    constructor
    · unfold u
      rw [abs_le]
      constructor <;> linarith [hh.1.1,hh.1.2,hk.1,hk.2]
    · unfold v
      rw [abs_le]
      constructor <;> linarith [hh.2.1,hh.2.2,ha.1,ha.2,hl,hb.2]
  have hs : u s≠0 ∨ v s≠0 := by
    by_contra hn
    push Not at hn
    have hx : x s=k := by unfold u at hn; linarith [hn.1]
    have hm : m s=l := by unfold v at hn; linarith [hn.2]
    have he := hstart.2
    rw [hx,hm,activeEnergy,entropy_self_zero,zero_add,sub_self] at he
    have hlevel := critical_wall_level_positive a b l η hb hη ha hl
    linarith
  obtain ⟨t₄,ht,hxu,hmv⟩ := rotating_reaches_negative_vertical u v A B s δ 1 hδ hs
    (hcx.sub continuous_const) (hcm.sub continuous_const) hA hB hbound hud hvd
  have hxt : x t₄=k := by unfold u at hxu; linarith
  have hml : m t₄<l := by unfold v at hmv; linarith
  have he := henergy t₄ ht.le
  rw [hxt,activeEnergy,entropy_self_zero,zero_add] at he
  have hpot : stripPotential b l η (m t₄)≤stripPotential b l η a := by
    rcases eq_or_lt_of_le (hn t₄ ht.le) with h|h
    · rw [←h]
    · exact (strip_potential_strict_anti_lower b l η hb hη ⟨lt_trans ha.1 ha.2,hl⟩
        ha ⟨(hstate t₄ ht.le).2.1,hml⟩ h).le
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.critical_active_lower_high_must_contact