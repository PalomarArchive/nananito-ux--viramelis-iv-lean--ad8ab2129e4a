module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import LowerNoWallClassification

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem lower_low_k_forces_escape (x m : ℝ→ℝ) (s a b H c k η l : ℝ)
    (ha : 0<a ∧ a<l) (hb : 0<b ∧ b<1) (hl : l<b) (hab : 2*b=1+a)
    (hη : 0<η) (hf : activeF b H c l=0)
    (hk : k≤shootingDl a l) (hk0 : k<shootingK0 b)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (a<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    ∃ t≥s,b≤m t := by
  by_contra hno
  push Not at hno
  let n:=shootingN a k
  have hbHalf : 1/2<b := by linarith [ha.1]
  have hk1 : k<1 := lt_trans hk0 (by unfold shootingK0; exact (div_lt_one (show 0<2*b by linarith)).mpr (by linarith))
  have hn0 : 0<n := by unfold n shootingN; exact div_pos ha.1 (by linarith)
  have hN : (1-k)*n=a/2 := by unfold n shootingN; field_simp [show 1-k≠0 by linarith]
  have hnb : n<b := by
    unfold n shootingN
    apply (div_lt_iff₀ (show 0<2*(1-k) by linarith)).mpr
    have hh := (lt_div_iff₀ (show 0<2*b by linarith [hb.1])).mp hk0
    nlinarith
  have hnl : n≤l := by
    unfold shootingDl at hk
    have h := (div_le_iff₀ (show 0<2*l by linarith [ha.1,ha.2])).mp (show a/(2*l)≤1-k by linarith)
    unfold n shootingN
    exact (div_le_iff₀ (show 0<2*(1-k) by linarith)).mpr (by nlinarith)
  have hst' : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1) := fun t ht=>⟨(hstate t ht).1,lt_trans ha.1 (hstate t ht).2.1,(hstate t ht).2.2⟩
  have hmn : ∀ t≥s,m t≤n := by
    intro t ht
    by_contra hh
    push Not at hh
    obtain ⟨u,hu,hu'⟩ := lower_escape_from_above_n x m t a b n k η hb ⟨hn0,hnb⟩ hk1 hη hab hN hh
      (fun z hz=>hst' z (le_trans ht hz)) (fun z hz=>hmd z (le_trans ht hz))
    exact (not_le_of_gt (hno u (le_trans ht hu))) hu'
  have han : a<n := lt_of_lt_of_le (hstate s le_rfl).2.1 (hmn s le_rfl)
  have hFa : 0<shootingF b k a := by
    unfold shootingF shootingH
    have hd : 0<1/(2*b)-k := sub_pos.mpr hk0
    have h := mul_nonneg hd.le (div_nonneg ha.1.le (sub_nonneg.mpr (lt_trans ha.2 hl).le))
    linarith [div_pos (show (0:ℝ)<1 by norm_num) (show 0<2*b by linarith [hb.1])]
  have hFn : shootingF b k n=1 := by
    rw [shootingF_eq_nullcline b k n hb.1 hnb]
    unfold nullcline
    apply (div_eq_iff (sub_ne_zero.mpr hnb.ne)).mpr
    nlinarith
  have hF (v : ℝ) : activeF b H c v=(v-l)*(2*b-v-l)/2 := by unfold activeF at *; nlinarith
  have hFneg (t : ℝ) (ht : s≤t) : activeF b H c (m t)≤0 := by
    rw [hF]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_trans (hmn t ht) hnl)) (by linarith [hl,hno t ht])) (by norm_num)
  have hmono : AntitoneOn x (Ici s) := by
    intro v hv w hw hvw
    rcases eq_or_lt_of_le hvw with he|hl'
    · simp [he]
    apply derivative_nonpositive_endpoint x (fun t=>activeXVel b H c (x t) (m t)) v w hl'
      (fun z hz=>(hxd z (le_trans hv hz.1)).continuousAt.continuousWithinAt)
      (fun z hz=>hxd z (le_trans hv hz.1.le))
    intro z hz
    have hzs := le_trans hv hz.1.le
    unfold activeXVel
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hstate z hzs).1.1.le (sub_nonneg.mpr (hstate z hzs).1.2.le)) (hFneg z hzs)
  obtain ⟨r,hr0,hr1,hx⟩:=antitone_tail_limit x s 0 (x s) hmono
    (fun t ht=>⟨(hstate t ht).1.1.le,hmono (show s∈Ici s by simp) ht ht⟩)
  have hrlt : r<1 := lt_of_le_of_lt hr1 (hstate s le_rfl).1.2
  rcases eq_or_lt_of_le hr0 with he|hr
  · rw [←he] at hx
    exact lower_confined_physical_x_not_zero x m s a b n k η hb ha.1 hnb hk0 hη hFa
      (fun t ht=>⟨(hstate t ht).1,(hstate t ht).2.1.le,hmn t ht⟩) hmd hx
  · have hlog : Tendsto (fun t=>logit (x t)) atTop (𝓝 (logit r)) :=
      (logit_deriv r ⟨hr,hrlt⟩).continuousAt.tendsto.comp hx
    let f:=fun t=>logit (x t)
    let g:=fun t=>activeF b H c (m t)
    let g' := fun t=>(b-m t)*activeMVel b η k (x t) (m t)
    have hfd : ∀ t≥s,HasDerivAt f (g t) t := fun t ht=>logit_derivative_along x t (g t) (hstate t ht).1 (hxd t ht)
    have hgd : ∀ t≥s,HasDerivAt g (g' t) t := by
      intro t ht
      have hh := (((hmd t ht).const_sub b).pow 2).div_const 2
      have hh' := hh.const_sub H
      convert hh'.sub_const c using 1
      · funext z; unfold g activeF; simp only [Pi.pow_apply]; ring
      · unfold g'
        ring
    obtain ⟨K,hK,hKB⟩:=activeMVel_bound b η k
    have hgb : ∀ t≥s,|g' t|≤K := by
      intro t ht
      have h := hKB (x t) (m t) (hstate t ht).1.1.le (hstate t ht).1.2.le (hst' t ht).2.1.le (hst' t ht).2.2.le
      unfold g'
      rw [abs_mul]
      have hba : |b-m t|≤1 := abs_le.mpr ⟨by linarith [hb.1,(hst' t ht).2.2],by linarith [hb.2,(hst' t ht).2.1]⟩
      calc
        _≤1*K := mul_le_mul hba h (abs_nonneg _) (by norm_num)
        _=K := one_mul _
    have hg0 := derivative_converges_zero f g g' s (logit r) K hK hfd hgd hgb hlog
    have hm : Tendsto m atTop (𝓝 l) := by
      apply tendsto_order.mpr
      constructor
      · intro y hy
        have hδ : 0<(b-l)*(l-y) := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hy)
        filter_upwards [eventually_ge_atTop s,(tendsto_order.mp hg0).1 (-(b-l)*(l-y)) (by linarith)] with t ht hg
        by_contra hn'
        push Not at hn'
        have h1 := sq_nonneg (m t-l)
        have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left hn' l) (sub_nonneg.mpr hl.le)
        unfold g at hg
        rw [hF] at hg
        nlinarith
      · intro y hy
        filter_upwards [eventually_ge_atTop s] with t ht
        exact lt_of_le_of_lt (le_trans (hmn t ht) hnl) hy
    have hp : 1≤shootingF b k l := by
      rw [←hFn]
      exact (shooting_F_strictMono b k hb.1 hk0).monotoneOn ⟨hn0,hnb⟩ ⟨lt_trans ha.1 ha.2,hl⟩ hnl
    let v:=fun t=>activeMVel b η k (x t) (m t)
    let A:=fun t=>activeMAccel b H c η k (x t) (m t)
    obtain ⟨E,hE,hEB⟩:=activeMAccel_bound b H c η k
    have hAd : ∀ t≥s,HasDerivAt v (A t) t := fun t ht=>activeMVel_derivative x m t b H c η k (hxd t ht) (hmd t ht)
    have hAB : ∀ t≥s,|A t|≤E := fun t ht=>hEB (x t) (m t) (hst' t ht).1.1.le (hst' t ht).1.2.le (hst' t ht).2.1.le (hst' t ht).2.2.le
    have hv0 := derivative_converges_zero m v A s l E hE hmd hAd hAB hm
    have hcont : Continuous (fun z:ℝ×ℝ=>activeMVel b η k z.1 z.2) := by unfold activeMVel activeB M; fun_prop
    have hlim := hcont.continuousAt.tendsto.comp (hx.prodMk_nhds hm)
    have hEq : activeMVel b η k r l=0 := tendsto_nhds_unique hlim hv0
    rw [activeMVel_shooting b k η r l hb.1 hl] at hEq
    have hpos : 0<η*M l*(b-l)*(shootingF b k l-r) :=
      mul_pos (mul_pos (mul_pos hη (mul_pos (lt_trans ha.1 ha.2) (by linarith [hb.2,hl]))) (sub_pos.mpr hl))
        (sub_pos.mpr (lt_of_lt_of_le hrlt hp))
    linarith

end
end ViramelisIV
#print axioms ViramelisIV.lower_low_k_forces_escape
