module
public import ShootingEnergy
public import ShootingPositiveW

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_initial_w_right_positive (x m : ℝ→ℝ) (s a b l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hη : 0<η)
    (hf : activeF b H c l=0) (hx : 0<x s ∧ x s<1)
    (hstart : m s=a ∧ x s=shootingF b k a)
    (hxd : HasDerivAt x (X (x s)*shootingG b H c η (m s)) s)
    (hmd : HasDerivAt m (shootingW b k x m s) s) :
    ∀ᶠ t in 𝓝[>] s,0<shootingW b k x m t := by
  let w:=shootingW b k x m
  have hw0 : w s=0 := by unfold w shootingW; rw [hstart.1,hstart.2,sub_self]
  have hwder := shooting_w_derivative x m s b k H c η (by rw [hstart.1]; exact (lt_trans ha.2 hl).ne) hxd hmd
  change HasDerivAt w (shootingSlope b k (m s)*w s-X (x s)*shootingG b H c η (m s)) s at hwder
  rw [hw0,mul_zero,zero_sub,hstart.1] at hwder
  have hg := (shooting_g_sign b H c η a l hb hη ⟨ha.1,lt_trans ha.2 hl⟩ ⟨lt_trans ha.1 ha.2,hl⟩ hf).1.mpr ha.2
  have hX : 0<X (x s) := by unfold X; exact mul_pos hx.1 (sub_pos.mpr hx.2)
  have hv : 0< -(X (x s)*shootingG b H c η a) := neg_pos.mpr (mul_neg_of_pos_of_neg hX hg)
  have hlim : Tendsto (slope w s) (𝓝[>] s) (𝓝 (-(X (x s)*shootingG b H c η a))) :=
    hwder.tendsto_slope.mono_left (nhdsWithin_mono s fun t ht=>ne_of_gt ht)
  filter_upwards [(tendsto_order.mp hlim).1 0 hv,self_mem_nhdsWithin] with t ht hst
  have hst' : s<t := hst
  rw [slope_def_field,hw0,sub_zero] at ht
  rcases div_pos_iff.mp ht with h|h
  · exact h.1
  · linarith [h.2]

theorem shooting_initial_departure (x m : ℝ→ℝ) (s a b l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hη : 0<η)
    (hf : activeF b H c l=0) (hx : 0<x s ∧ x s<1)
    (hstart : m s=a ∧ x s=shootingF b k a)
    (hxd : HasDerivAt x (X (x s)*shootingG b H c η (m s)) s)
    (hmd : ∀ t≥s,HasDerivAt m (shootingW b k x m t) t) :
    ∃ ε>0,∀ t∈Ioo s (s+ε),a<m t := by
  have he := shooting_initial_w_right_positive x m s a b l H c k η hb ha hl hη hf hx hstart hxd (hmd s le_rfl)
  obtain ⟨ε,hε,hεb⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨ε,hε,?_⟩
  intro t ht
  have h := derivative_positive_endpoint m (shootingW b k x m) s t ht.1
    (fun z hz=>(hmd z hz.1).continuousAt.continuousWithinAt)
    (fun z hz=>hmd z hz.1.le) (by
      intro z hz
      have hzBall : z∈Metric.ball s ε ∩ Ioi s := by
        refine ⟨?_,hz.1⟩
        rw [Metric.mem_ball,Real.dist_eq]
        exact abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2,ht.2]⟩
      exact hεb hzBall)
  simpa only [hstart.1] using h

theorem shooting_energy_strict_from_tangent (x m : ℝ→ℝ) (s b H c k η a l : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hk : k<1/(2*b)) (ha : 0<a ∧ a<l) (hl : l<b)
    (hf : activeF b H c l=0) (hstart : m s=a)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<b))
    (hxd : ∀ t≥s,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (shootingW b k x m t) t) :
    ∀ t>s,activeEnergy b l (shootingF b k l) η (x s) (m s)
      <activeEnergy b l (shootingF b k l) η (x t) (m t) := by
  let V:=fun t=>activeEnergy b l (shootingF b k l) η (x t) (m t)
  let V':=fun t=>(shootingF b k (m t)-shootingF b k l)*shootingG b H c η (m t)
  have hl' : 0<l ∧ l<b := ⟨lt_trans ha.1 ha.2,hl⟩
  have hV : HasDerivAt V (V' s) s :=
    shooting_energy_derivative_rescaled x m s b H c k η l hb hη hf (hstate s le_rfl).1 (hstate s le_rfl).2 (hxd s le_rfl) (hmd s le_rfl)
  have hVp : 0<V' s := shooting_energy_increasing b H c k η (x s) (m s) l hb.1.ne'
    (hstate s le_rfl).2 hl' hη (lt_trans (hstate s le_rfl).2.2 hb.2) hk hf (by rw [hstart]; exact ha.2.ne)
  intro t ht
  obtain ⟨u,hu,hu'⟩ := positive_derivative_right_of_zero (fun z=>V z-V s) s t (V' s) ht hVp (hV.sub_const (V s)) (by simp)
  have hmono := shooting_energy_increasing_path x m s b H c k η l hb hη hk hl' hf hstate hxd hmd u t hu.1.le hu.2.le
  change V u≤V t at hmono
  change V s<V t
  linarith

theorem first_wall_return_incoming (m : ℝ→ℝ) (s t a v : ℝ)
    (hst : s<t) (hmt : m t=a) (hm : ∀ u∈Ioo s t,a<m u)
    (hd : HasDerivAt m v t) : v≤0 := by
  by_contra hn
  push Not at hn
  have hlim : Tendsto (slope m t) (𝓝[<] t) (𝓝 v) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono t fun u hu=>ne_of_lt hu)
  have hafter : ∀ᶠ u in 𝓝[<] t,s<u := nhdsWithin_le_nhds (Ioi_mem_nhds hst)
  obtain ⟨u,⟨hu,hut⟩,hsu⟩ := (((tendsto_order.mp hlim).1 0 hn).and self_mem_nhdsWithin).and hafter |>.exists
  have hh := hm u ⟨hsu,hut⟩
  rw [slope_def_field,hmt] at hu
  rcases div_pos_iff.mp hu with h|h
  · have hut' : u<t := hut
    linarith [h.2]
  · linarith [h.1]

theorem shooting_first_wall_return_strict (x m : ℝ→ℝ) (s t a b l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hk : k<1/(2*b)) (ha : 0<a ∧ a<l) (hl : l<b)
    (hf : activeF b H c l=0)
    (hstate : ∀ u≥s,(0<x u ∧ x u<1) ∧ (0<m u ∧ m u<b))
    (hxd : ∀ u≥s,HasDerivAt x (X (x u)*shootingG b H c η (m u)) u)
    (hmd : ∀ u≥s,HasDerivAt m (shootingW b k x m u) u)
    (hstart : m s=a ∧ x s=shootingF b k a)
    (hst : s<t) (hmt : m t=a) (hm : ∀ u∈Ioo s t,a<m u) :
    shootingW b k x m t<0 ∧ shootingF b k a<x t := by
  have hle := first_wall_return_incoming m s t a _ hst hmt hm (hmd t hst.le)
  have hne : shootingW b k x m t≠0 := by
    intro he
    have hV := shooting_energy_strict_from_tangent x m s b H c k η a l hb hη hk ha hl hf hstart.1 hstate hxd hmd t hst
    have he' : x t=shootingF b k a := by unfold shootingW at he; rw [hmt] at he; linarith
    rw [hmt,he',hstart.1,hstart.2] at hV
    exact (lt_irrefl _ hV)
  have hlt : shootingW b k x m t<0 := lt_of_le_of_ne hle hne
  refine ⟨hlt,?_⟩
  unfold shootingW at hlt
  rw [hmt] at hlt
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.shooting_initial_w_right_positive
#print axioms ViramelisIV.shooting_initial_departure
#print axioms ViramelisIV.shooting_energy_strict_from_tangent
#print axioms ViramelisIV.first_wall_return_incoming
#print axioms ViramelisIV.shooting_first_wall_return_strict
