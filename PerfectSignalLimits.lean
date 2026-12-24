module
public import LyapunovConvergence

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem derivative_converges_zero (f g h : ℝ→ℝ) (s r C : ℝ)
    (hC : 0≤C) (hf : ∀ t≥s, HasDerivAt f (g t) t)
    (hg : ∀ t≥s, HasDerivAt g (h t) t) (hb : ∀ t≥s, |h t|≤C)
    (hl : Tendsto f atTop (𝓝 r)) : Tendsto g atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let τ := ε/(2*(C+1))
  have hτ : 0<τ := div_pos hε (by linarith)
  have hτC : C*τ≤ε/2 := by
    have hh : τ*(2*(C+1))=ε := div_mul_cancel₀ _ (by linarith : 2*(C+1)≠0)
    nlinarith
  let d := ε*τ/8
  have hd : 0<d := by unfold d; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hl) d hd)
  let T0 := max s T
  filter_upwards [eventually_ge_atTop T0] with t ht
  have hts : s≤t := le_trans (le_max_left _ _) ht
  have htT : T≤t := le_trans (le_max_right _ _) ht
  have h1 := hT t htT
  have h2 := hT (t+τ) (by linarith)
  rw [Real.dist_eq] at h1 h2 ⊢
  simp only [sub_zero]
  by_contra hn
  push Not at hn
  have hclose : ∀ z∈Ioo t (t+τ), |g z-g t|≤ε/2 := by
    intro z hz
    have hh := derivative_abs_endpoint g h t z C hz.1
      (fun u hu=>(hg u (le_trans hts hu.1)).continuousAt.continuousWithinAt)
      (fun u hu=>hg u (le_trans hts hu.1.le)) (fun u hu=>hb u (le_trans hts hu.1.le))
    have hh' : C*(z-t)≤C*τ := mul_le_mul_of_nonneg_left (by linarith [hz.2]) hC
    linarith
  obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope f g (show t<t+τ by linarith)
    (fun z hz=>(hf z (le_trans hts hz.1)).continuousAt.continuousWithinAt)
    (fun z hz=>hf z (le_trans hts hz.1.le))
  have hnear := hclose u hu
  have hgu : ε/2≤|g u| := by
    have hh := abs_add_le (g u) (g t-g u)
    rw [show g u+(g t-g u)=g t by ring,abs_sub_comm (g t) (g u)] at hh
    linarith
  rw [hu',abs_div,abs_of_pos (show 0<t+τ-t by linarith)] at hgu
  have hlarge := (le_div_iff₀ (show 0<t+τ-t by linarith)).mp hgu
  have hsmall : |f (t+τ)-f t|<2*d := by
    have hh := abs_add_le (f (t+τ)-r) (r-f t)
    rw [show f (t+τ)-r+(r-f t)=f (t+τ)-f t by ring,abs_sub_comm r (f t)] at hh
    linarith
  unfold d at hsmall
  nlinarith [mul_pos hε hτ]

theorem perfect_low_k_uniform_bound (x m k a m0 : ℝ)
    (hx : 0≤x ∧ x≤1) (hm : m0≤m ∧ m≤a) (hm0 : 0≤m0) (hk : k≤1/2) :
    min m0 (1-a)/2≤activeB (1/2) k x m := by
  have he : activeB (1/2) k x m =
    (1-x)*(1-m)/2+x*m/2+(1/2-k)*m := by unfold activeB; ring
  have h1 := mul_nonneg (show 0≤1-x by linarith [hx.2])
    (show 0≤1-m-min m0 (1-a) by linarith [hm.2,min_le_right m0 (1-a)])
  have h2 := mul_nonneg hx.1 (show 0≤m-min m0 (1-a) by linarith [hm.1,min_le_left m0 (1-a)])
  rw [he]
  nlinarith [mul_nonneg (show 0≤1/2-k by linarith) (le_trans hm0 hm.1)]

theorem perfect_low_k_m_limit (x m : ℝ→ℝ) (s k η : ℝ)
    (hη : 0<η) (hk : k≤1/2)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s, HasDerivAt m (η*M (m t)*activeB (1/2) k (x t) (m t)) t) :
    Tendsto m atTop (𝓝 1) := by
  have hmono : ∀ a b, s≤a → a≤b → m a≤m b := by
    intro a b ha hab
    apply path_monotone m (fun t=>η*M (m t)*activeB (1/2) k (x t) (m t)) s hmd _ a b ha hab
    intro t ht
    have hh := hstate t ht
    have hB := perfect_low_k_field_positive (x t) (m t) k ⟨hh.1.1.le,hh.1.2⟩ hh.2 hk
    have hM : 0<M (m t) := by unfold M; exact mul_pos hh.2.1 (sub_pos.mpr hh.2.2)
    positivity
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hcross : ∃ T≥s, a<m T := by
      by_contra hn
      push Not at hn
      let δ := η*min (m s) (1-a)/2
      have hδ : 0<δ := by
        unfold δ
        have hmin : 0<min (m s) (1-a) := lt_min (hstate s le_rfl).2.1 (by linarith)
        positivity
      have hmd' : ∀ t≥s, HasDerivAt m (X (m t)*(η*activeB (1/2) k (x t) (m t))) t := by
        intro t ht
        convert hmd t ht using 1
        unfold X M
        ring
      have hv : ∀ t≥s, δ≤η*activeB (1/2) k (x t) (m t) := by
        intro t ht
        have hh := hstate t ht
        have hb := perfect_low_k_uniform_bound (x t) (m t) k a (m s)
          ⟨hh.1.1.le,hh.1.2.le⟩ ⟨hmono s t le_rfl ht,hn t ht⟩ (hstate s le_rfl).2.1.le hk
        unfold δ
        nlinarith [mul_nonneg hη.le (show 0≤activeB (1/2) k (x t) (m t)-min (m s) (1-a)/2 by linarith)]
      have hm := logit_growth_limit_one m (fun t=>η*activeB (1/2) k (x t) (m t)) s δ hδ
        (fun t ht=>(hstate t ht).2) hmd' hv
      have hev := ((tendsto_order.mp hm).1 a ha).and (eventually_ge_atTop s)
      obtain ⟨T,hT⟩ := hev.exists
      exact (not_lt_of_ge (hn T hT.2)) hT.1
    obtain ⟨T,hT,hTa⟩ := hcross
    filter_upwards [eventually_ge_atTop T] with t ht
    exact lt_of_lt_of_le hTa (hmono T t hT ht)
  · intro a ha
    filter_upwards [eventually_ge_atTop s] with t ht
    exact lt_trans (hstate t ht).2.2 ha

theorem perfect_low_k_extinction (x m : ℝ→ℝ) (s k η c : ℝ)
    (hη : 0<η) (hk : k≤1/2) (hc : 0<c)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (X (x t)*(m t*(1-m t)/2-c)) t)
    (hmd : ∀ t≥s, HasDerivAt m (η*M (m t)*activeB (1/2) k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 1) := by
  have hm := perfect_low_k_m_limit x m s k η hη hk hstate hmd
  refine ⟨?_,hm⟩
  have hh : 1-c<1 := by linarith
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_order.mp hm).1 (1-c) hh)
  let T0 := max s T
  apply logit_decay_limit_zero x (fun t=>m t*(1-m t)/2-c) T0 (c/2) (by positivity)
  · exact fun t ht=>(hstate t (le_trans (le_max_left _ _) ht)).1
  · exact fun t ht=>hxd t (le_trans (le_max_left _ _) ht)
  · intro t ht
    have hx := (hstate t (le_trans (le_max_left _ _) ht)).2
    have hh := hT t (le_trans (le_max_right _ _) ht)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr hx.2.le)]

end
end ViramelisIV
#print axioms ViramelisIV.derivative_converges_zero
#print axioms ViramelisIV.perfect_low_k_uniform_bound
#print axioms ViramelisIV.perfect_low_k_m_limit
#print axioms ViramelisIV.perfect_low_k_extinction
