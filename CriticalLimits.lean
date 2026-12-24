module
public import CriticalEnergy

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem perfect_critical_x_limit_off_center (x m : ℝ → ℝ) (s η c r : ℝ)
    (hη : 0<η) (hr : 0<r ∧ r<1) (hrne : r≠1/2)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t)
    (hm : Tendsto m atTop (𝓝 r)) : Tendsto x atTop (𝓝 1) := by
  let g := fun t=>perfectMVel η 1 (x t) (m t)
  obtain ⟨D,hD,hDb⟩ := perfectMAccel_bound η 1 c
  have hgD : ∀ t≥s, HasDerivAt g (perfectMAccel η 1 c (x t) (m t)) t :=
    fun t ht=>perfectMVel_derivative x m t η 1 c (hxd t ht) (hmd t ht)
  have hgDb : ∀ t≥s, |perfectMAccel η 1 c (x t) (m t)|≤D := by
    intro t ht
    have hh := hstate t ht
    exact hDb (x t) (m t) hh.1.1.le hh.1.2.le hh.2.1.le hh.2.2.le
  have hg0 := derivative_converges_zero m g (fun t=>perfectMAccel η 1 c (x t) (m t)) s r D hD hmd hgD hgDb hm
  let h := fun t=> -η*M (m t)*(m t-1/2)
  have hh : Tendsto h atTop (𝓝 (-η*M r*(r-1/2))) := by
    have hc : Continuous (fun z:ℝ=> -η*M z*(z-1/2)) := by unfold M; fun_prop
    exact hc.continuousAt.tendsto.comp hm
  have hnon : -η*M r*(r-1/2)≠0 := by
    unfold M
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hη.ne') (mul_ne_zero hr.1.ne' (sub_ne_zero.mpr hr.2.ne'))) (sub_ne_zero.mpr hrne)
  have hq := hg0.div hh hnon
  have hq' : Tendsto (fun t=>1-x t) atTop (𝓝 0) := by
    have hq'' : Tendsto (g / h) atTop (𝓝 0) := by simpa using hq
    apply hq''.congr'
    have hne : ∀ᶠ t : ℝ in atTop, m t≠1/2 := by
      have hh := (Metric.tendsto_nhds.mp hm) |r-1/2| (abs_pos.mpr (sub_ne_zero.mpr hrne))
      filter_upwards [hh] with t ht
      intro he
      rw [he,Real.dist_eq,abs_sub_comm] at ht
      exact (lt_irrefl _) ht
    filter_upwards [hne,eventually_ge_atTop s] with t hne' ht
    have hMs : M (m t)≠0 := by unfold M; exact mul_ne_zero (hstate t ht).2.1.ne' (sub_ne_zero.mpr (hstate t ht).2.2.ne')
    change g t / h t = 1-x t
    unfold g h
    rw [perfect_critical_velocity]
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hη.ne') hMs) (sub_ne_zero.mpr hne'))).mpr
    ring
  have he := (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1:ℝ)) atTop (𝓝 1)).sub hq'
  convert he using 1
  · funext t; ring
  · norm_num

theorem perfect_critical_x_limit_at_center (x m : ℝ → ℝ) (s η c : ℝ)
    (hη : 0<η) (hc : c<1/8) (hs : m s=1/2)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t) :
    Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (1/2)) := by
  have hm : ∀ t≥s, m t=1/2 := fun t ht=>(perfect_critical_side x m s η t hη hstate hmd ht).2.2 hs
  constructor
  · apply logit_growth_limit_one x (fun t=>(m t)*(1-m t)/2-c) s (1/8-c) (by linarith)
      (fun t ht=>(hstate t ht).1) hxd
    intro t ht
    rw [hm t ht]
    norm_num
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop s] with t ht
    exact (hm t ht).symm

theorem perfect_critical_limit_inside_roots (x m : ℝ → ℝ) (s c r : ℝ)
    (hc : 0<c ∧ c<1/8)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hx : Tendsto x atTop (𝓝 1))
    (hb : (∀ t≥s,m t≤r) ∨ (∀ t≥s,r≤m t))
    (hl : (∀ t≥s,m t≤r) → r≤1/2)
    (hu : (∀ t≥s,r≤m t) → 1/2≤r) :
    rootL 1 c<r ∧ r<rootU 1 c := by
  obtain ⟨hL,hU,hLf,hUf⟩ := perfect_root_zero_and_order c hc
  have hbound : ∀ t≥s, 0≤m t ∧ m t≤1 := fun t ht=>⟨(hstate t ht).2.1.le,(hstate t ht).2.2.le⟩
  have hcontra : (∀ t≥s, (m t)*(1-m t)/2-c ≤ 0) → False := by
    intro hf
    have hmono : AntitoneOn x (Ici s) := by
      intro a ha b hb' hab
      rcases hab.eq_or_lt with he|hl'
      · simp [he]
      apply derivative_nonpositive_endpoint x (fun t=>perfectXVel c (x t) (m t)) a b hl'
      · exact fun z hz=>(hxd z (le_trans ha hz.1)).continuousAt.continuousWithinAt
      · exact fun z hz=>hxd z (le_trans ha hz.1.le)
      · intro t ht
        have hh := hstate t (le_trans ha ht.1.le)
        unfold perfectXVel X
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hh.1.1.le (sub_nonneg.mpr hh.1.2.le)) (hf t (le_trans ha ht.1.le))
    have hle : (1:ℝ)≤x s := le_of_tendsto hx (by
      filter_upwards [eventually_ge_atTop s] with t ht
      exact hmono (show s∈Ici s by simp) ht ht)
    linarith [(hstate s le_rfl).1.2]
  rcases hb with ha|hb
  · have hr := hl ha
    refine ⟨?_,by linarith [hU.1]⟩
    by_contra hn
    push Not at hn
    apply hcontra
    intro t ht
    have he := ha t ht
    have hprod := mul_nonneg (show 0≤rootL 1 c-m t by linarith) (show 0≤1-rootL 1 c-m t by linarith [hL.2])
    nlinarith
  · have hr := hu hb
    refine ⟨by linarith [hL.2],?_⟩
    by_contra hn
    push Not at hn
    apply hcontra
    intro t ht
    have he := hb t ht
    have hprod := mul_nonneg (show 0≤m t-rootU 1 c by linarith) (show 0≤m t+rootU 1 c-1 by linarith [hU.1])
    nlinarith

end
end ViramelisIV
#print axioms ViramelisIV.perfect_critical_x_limit_off_center
#print axioms ViramelisIV.perfect_critical_x_limit_at_center
#print axioms ViramelisIV.perfect_critical_limit_inside_roots
