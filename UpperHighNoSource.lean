module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import UpperAwayFromB

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem upper_high_tail_impossible_no_source (x m : ℝ→ℝ) (s b H c k η u : ℝ)
    (hb : 0<b ∧ b<1) (hu : b<u ∧ u<1) (hη : 0<η) (hk : 0<k)
    (hd : 1/2-k*b<0) (hf : activeF b H c u=0)
    (hp : 1≤nullcline b k u)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hhigh : ∀ t≥s,u≤m t) : False := by
  have hF (v : ℝ) : activeF b H c v= -(v-u)*(v+u-2*b)/2 := by unfold activeF at *; nlinarith
  have hFneg (t : ℝ) (ht : s≤t) : activeF b H c (m t)≤0 := by
    rw [hF]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (hhigh t ht))) (by linarith [hhigh t ht,hu.1])) (by norm_num)
  have hmono : AntitoneOn x (Ici s) := by
    intro v hv w hw hvw
    rcases eq_or_lt_of_le hvw with he|hl
    · simp [he]
    apply derivative_nonpositive_endpoint x (fun t=>activeXVel b H c (x t) (m t)) v w hl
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
  · have hx0 : Tendsto x atTop (𝓝 0) := by rw [←he] at hx; exact hx
    let d:=(k*b-1/2)/2
    have hd0 : 0<d := by unfold d; linarith
    obtain ⟨T,hT⟩:=eventually_atTop.1 ((tendsto_order.mp hx0).2 d hd0)
    let S:=max s T
    have hB (t : ℝ) (ht : S≤t) : activeB b k (x t) (m t)≤ -d := by
      have hts := le_trans (le_max_left _ _) ht
      have h1 := mul_nonneg (hstate t hts).1.1.le (show 0≤1-(m t-b) by linarith [(hstate t hts).2.2,hb.1])
      have h2 := mul_nonneg hk.le (show 0≤m t-b by linarith [hhigh t hts,hu.1])
      have h3 := hT t (le_trans (le_max_right _ _) ht)
      unfold activeB d at *
      nlinarith
    let D:=η*d
    have hD : 0<D := mul_pos hη hd0
    let L:= logit (m S)-logit u+1
    have hL : 0<L := by
      have hmu : u∈Ioo (0:ℝ) 1 := ⟨lt_trans hb.1 hu.1,hu.2⟩
      have hmS : m S∈Ioo (0:ℝ) 1 := (hstate S (le_max_left _ _)).2
      have he := logit_strictMono_unit.monotoneOn hmu hmS (hhigh S (le_max_left _ _))
      unfold L
      linarith
    let U:=S+L/D
    have hSU : S≤U := le_add_of_nonneg_right (div_nonneg hL.le hD.le)
    let f:=fun t=>logit (m t)
    have hfd : ∀ t≥S,HasDerivAt f (η*activeB b k (x t) (m t)) t := by
      intro t ht
      have hts := le_trans (le_max_left _ _) ht
      have hm := (hstate t hts).2
      have hh := (logit_deriv (m t) hm).comp t (hmd t hts)
      have hM : M (m t)≠0 := (mul_pos hm.1 (sub_pos.mpr hm.2)).ne'
      convert hh using 1
      · rfl
      · unfold activeMVel
        change η*activeB b k (x t) (m t)= (1/M (m t))*(η*M (m t)*activeB b k (x t) (m t))
        field_simp [hM]
    have he := right_deriv_upper_bound f (fun t=>η*activeB b k (x t) (m t)) S U (-D) hSU
      (fun t ht=>(hfd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht=>(hfd t ht.1.le).hasDerivWithinAt)
      (fun t ht=>by unfold D; nlinarith [mul_le_mul_of_nonneg_left (hB t ht.1.le) hη.le])
    have hprod : (-D)*(U-S)= -L := by unfold U; field_simp [hD.ne']; ring
    rw [hprod] at he
    have hlog := logit_strictMono_unit.monotoneOn
      (show u∈Ioo (0:ℝ) 1 from ⟨lt_trans hb.1 hu.1,hu.2⟩)
      (show m U∈Ioo (0:ℝ) 1 from (hstate U (le_trans (le_max_left s T) hSU)).2)
      (hhigh U (le_trans (le_max_left s T) hSU))
    unfold f L at he
    linarith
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
      have h := hKB (x t) (m t) (hstate t ht).1.1.le (hstate t ht).1.2.le (hstate t ht).2.1.le (hstate t ht).2.2.le
      unfold g'
      rw [abs_mul]
      have hba : |b-m t|≤1 := abs_le.mpr ⟨by linarith [hb.1,(hstate t ht).2.2],by linarith [hb.2,(hstate t ht).2.1]⟩
      calc
        _≤1*K := mul_le_mul hba h (abs_nonneg _) (by norm_num)
        _=K := one_mul _
    have hg0 := derivative_converges_zero f g g' s (logit r) K hK hfd hgd hgb hlog
    have hm : Tendsto m atTop (𝓝 u) := by
      apply tendsto_order.mpr
      constructor
      · intro a ha
        filter_upwards [eventually_ge_atTop s] with t ht
        exact lt_of_lt_of_le ha (hhigh t ht)
      · intro a ha
        have hδ : 0<(u-b)*(a-u) := mul_pos (sub_pos.mpr hu.1) (sub_pos.mpr ha)
        filter_upwards [eventually_ge_atTop s,(tendsto_order.mp hg0).1 (-(u-b)*(a-u)) (by linarith)] with t ht hg
        by_contra hn
        push Not at hn
        have h1 := mul_nonneg (sub_nonneg.mpr (hhigh t ht)) (sub_nonneg.mpr (hhigh t ht))
        have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hn u) (sub_nonneg.mpr hu.1.le)
        unfold g at hg
        rw [hF] at hg
        nlinarith
    let v:=fun t=>activeMVel b η k (x t) (m t)
    let A:=fun t=>activeMAccel b H c η k (x t) (m t)
    obtain ⟨E,hE,hEB⟩:=activeMAccel_bound b H c η k
    have hAd : ∀ t≥s,HasDerivAt v (A t) t := fun t ht=>activeMVel_derivative x m t b H c η k (hxd t ht) (hmd t ht)
    have hAB : ∀ t≥s,|A t|≤E := fun t ht=>hEB (x t) (m t) (hstate t ht).1.1.le (hstate t ht).1.2.le (hstate t ht).2.1.le (hstate t ht).2.2.le
    have hv0 := derivative_converges_zero m v A s u E hE hmd hAd hAB hm
    have hcont : Continuous (fun z:ℝ×ℝ=>activeMVel b η k z.1 z.2) := by unfold activeMVel activeB M; fun_prop
    have hlim := hcont.continuousAt.tendsto.comp (hx.prodMk_nhds hm)
    have hEq : activeMVel b η k r u=0 := tendsto_nhds_unique hlim hv0
    unfold activeMVel at hEq
    rw [activeB_factor b k r u hu.1.ne'] at hEq
    have hneg : η*M u*((u-b)*(r-nullcline b k u))<0 :=
      mul_neg_of_pos_of_neg (mul_pos hη (mul_pos (lt_trans hb.1 hu.1) (sub_pos.mpr hu.2)))
        (mul_neg_of_pos_of_neg (sub_pos.mpr hu.1) (sub_neg.mpr (lt_of_lt_of_le hrlt hp)))
    linarith

end
end ViramelisIV
#print axioms ViramelisIV.upper_high_tail_impossible_no_source
