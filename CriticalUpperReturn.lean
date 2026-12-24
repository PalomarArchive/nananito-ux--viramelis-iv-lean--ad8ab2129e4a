module
public import CriticalUpperCompact

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem critical_active_upper_returns (x m : ℝ→ℝ) (s z b r H c k η : ℝ)
    (hb : 0<b ∧ b<1) (hr : b<r ∧ r<z ∧ z<1)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0)
    (hstart : x s=k ∧ m s=z)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hcx : Continuous x) (hcm : Continuous m) :
    ∃ t>s,x t=k ∧ m t=z := by
  obtain ⟨n,d,hbn,hnr,hpos,hcompact,henergy⟩ :=
    critical_active_upper_compact x m s z b r H c k η hb hr hk hη hd hf hstart hstate hxd hmd hcm
  let u:=fun t=>x t-k
  let v:=fun t=>r-m t
  let A:=fun t=>X (x t)*(m t+r-2*b)/2
  let B:=fun t=>η*M (m t)*(m t-b)
  let δ:=min (d*(r-b)/2) (η*n*(1-z)*(n-b))
  have hδ : 0<δ := lt_min (div_pos (mul_pos hpos (sub_pos.mpr hr.1)) (by norm_num))
    (mul_pos (mul_pos (mul_pos hη (lt_trans hb.1 hbn)) (sub_pos.mpr hr.2.2)) (sub_pos.mpr hbn))
  have hA : ∀ t≥s,δ≤A t := by
    intro t ht
    have hh := hcompact t ht
    have hm : r-b≤m t+r-2*b := by linarith [hh.1]
    have h1 := mul_le_mul hh.2.2 hm (by linarith [hr.1]) (le_trans hpos.le hh.2.2)
    exact le_trans (min_le_left _ _) (by unfold A; linarith)
  have hB : ∀ t≥s,δ≤B t := by
    intro t ht
    have hh := hcompact t ht
    have hm : n*(1-z)≤M (m t) := by
      unfold M
      exact mul_le_mul hh.1 (by linarith [hh.2.1]) (sub_nonneg.mpr hr.2.2.le) (le_trans (lt_trans hb.1 hbn).le hh.1)
    have h1 : η*(n*(1-z))≤η*M (m t) := mul_le_mul_of_nonneg_left hm hη.le
    have h2 := mul_le_mul h1 (show n-b≤m t-b by linarith [hh.1]) (sub_nonneg.mpr hbn.le)
      (mul_nonneg hη.le (by unfold M; exact mul_nonneg (hstate t ht).2.1.le (sub_nonneg.mpr (hstate t ht).2.2.le)))
    exact le_trans (min_le_right _ _) (by unfold B; nlinarith only [h2])
  have hud : ∀ t≥s,HasDerivAt u (A t*v t) t := by
    intro t ht
    convert (hxd t ht).sub_const k using 1
    unfold A v activeXVel activeF at *
    have h := congrArg (fun w:ℝ=>X (x t)*w) hf
    linarith only [h,show X (x t)*(m t+r-2*b)/2*(r-m t) =
      X (x t)*(H-(m t-b)^2/2-c)-X (x t)*(H-(r-b)^2/2-c) by ring]
  have hvd : ∀ t≥s,HasDerivAt v (-B t*u t) t := by
    intro t ht
    convert (hmd t ht).const_sub r using 1
    unfold B u activeMVel activeB
    have h:=congrArg (fun w:ℝ=>η*M (m t)*w) hd
    linarith only [h,show -(η*M (m t)*(m t-b))*(x t-k)=
      -(η*M (m t)*(1/2-k*m t+x t*(m t-b)))+η*M (m t)*(1/2-k*b) by ring]
  have hbound : ∀ t≥s,|u t|≤1 ∧ |v t|≤1 := by
    intro t ht
    have hh := hstate t ht
    constructor
    · unfold u
      rw [abs_le]
      constructor <;> linarith [hh.1.1,hh.1.2,hk.1,hk.2]
    · unfold v
      rw [abs_le]
      constructor <;> linarith [hh.2.1,hh.2.2,hb.1,hr.1,hr.2.1,hr.2.2]
  obtain ⟨t₁,t₂,t₃,t₄,h₁,h₂,h₃,h₄,_,_,_,_,_,_,hxu,hmv⟩ :=
    rotating_four_crossings u v A B s δ 1 hδ (by unfold u v; rw [hstart.1,hstart.2]; exact ⟨sub_self _,sub_neg.mpr hr.2.1⟩)
      (hcx.sub continuous_const) (continuous_const.sub hcm) hA hB hbound hud hvd
  have ht : s<t₄ := by linarith
  have hxt : x t₄=k := by unfold u at hxu; linarith
  have hmr : r<m t₄ := by unfold v at hmv; linarith
  have he := henergy t₄ ht.le
  rw [hxt,activeEnergy,entropy_self_zero,zero_add] at he
  have hpot : stripPotential b r η (m t₄)=stripPotential b r η z := by linarith
  have hm := (strip_potential_strict_mono_right_of_root b r η hb hη ⟨hr.1,lt_trans hr.2.1 hr.2.2⟩).injOn
    ⟨hmr,(hstate t₄ ht.le).2.2⟩ ⟨hr.2.1,hr.2.2⟩ hpot
  exact ⟨t₄,ht,hxt,hm⟩

theorem critical_active_upper_level_exists_returns (z b r H c k η : ℝ)
    (hb : 0<b ∧ b<1) (hr : b<r ∧ r<z ∧ z<1)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0) :
    ∃ (x m : ℝ→ℝ), x 0=k ∧ m 0=z ∧
      (∀ t≥0,(0<x t ∧ x t<1) ∧ b<m t ∧ m t<1) ∧
      (∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t) ∧
      ∃ T>0,x T=k ∧ m T=z := by
  obtain ⟨x,m,hx,hm,hstate,hxd,hmd,hcx,hcm⟩ := active_global_interior_exists b H c η k k z hk
    ⟨lt_trans hb.1 (lt_trans hr.1 hr.2.1),hr.2.2⟩
  obtain ⟨n,d,hbn,hnr,hpos,hcompact,_⟩ := critical_active_upper_compact x m 0 z b r H c k η hb hr hk hη hd hf
    ⟨hx,hm⟩ hstate hxd hmd hcm
  exact ⟨x,m,hx,hm,fun t ht=>⟨(hstate t ht).1,lt_of_lt_of_le hbn (hcompact t ht).1,(hstate t ht).2.2⟩,
    hxd,hmd,critical_active_upper_returns x m 0 z b r H c k η hb hr hk hη hd hf ⟨hx,hm⟩ hstate hxd hmd hcx hcm⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_active_upper_returns
#print axioms ViramelisIV.critical_active_upper_level_exists_returns