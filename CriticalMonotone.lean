module
public import PerfectCritical

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem monotone_tail_limit (f : ℝ → ℝ) (s lo hi : ℝ)
    (hmono : MonotoneOn f (Ici s))
    (hb : ∀ t≥s, lo≤f t ∧ f t≤hi) :
    ∃ r, lo≤r ∧ r≤hi ∧ Tendsto f atTop (𝓝 r) := by
  let g := fun t : ℝ => f (max t s)
  have hg : Monotone g := by
    intro a b hab
    exact hmono (show max a s ∈ Ici s by simp) (show max b s ∈ Ici s by simp) (max_le_max_right _ hab)
  have hbd : BddAbove (range g) := ⟨hi,by
    rintro z ⟨t,rfl⟩
    exact (hb _ (le_max_right _ _)).2⟩
  have ht := tendsto_atTop_ciSup hg hbd
  have he : g =ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop s] with t ht
    simp [g,max_eq_left ht]
  have hl := ht.congr' he
  refine ⟨⨆ i, g i,?_,?_,hl⟩
  · exact ge_of_tendsto hl (by filter_upwards [eventually_ge_atTop s] with t ht; exact (hb t ht).1)
  · exact le_of_tendsto hl (by filter_upwards [eventually_ge_atTop s] with t ht; exact (hb t ht).2)

theorem antitone_tail_limit (f : ℝ → ℝ) (s lo hi : ℝ)
    (hmono : AntitoneOn f (Ici s))
    (hb : ∀ t≥s, lo≤f t ∧ f t≤hi) :
    ∃ r, lo≤r ∧ r≤hi ∧ Tendsto f atTop (𝓝 r) := by
  have hmono' : MonotoneOn (fun t=>-f t) (Ici s) := by
    intro a ha b hb' hab
    exact neg_le_neg (hmono ha hb' hab)
  obtain ⟨r,hrl,hru,hr⟩ := monotone_tail_limit (fun t=>-f t) s (-hi) (-lo) hmono'
    (fun t ht=>⟨neg_le_neg (hb t ht).2,neg_le_neg (hb t ht).1⟩)
  refine ⟨-r,by linarith,by linarith,?_⟩
  simpa using hr.neg

theorem perfect_critical_side (x m : ℝ → ℝ) (s η t : ℝ)
    (hη : 0<η) (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t) (ht : s≤t) :
    (m s<1/2 → m t<1/2) ∧ (1/2<m s → 1/2<m t) ∧ (m s=1/2 → m t=1/2) := by
  have hc : ContinuousOn m (Icc s t) := fun z hz => (hmd z hz.1).continuousAt.continuousWithinAt
  constructor
  · intro hs
    by_contra hn
    push Not at hn
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc ht hc (show (1/2:ℝ)∈Icc (m s) (m t) from ⟨hs.le,hn⟩)
    exact perfect_critical_never_hits_center x m s η hη hstate hmd hs.ne z hz.1 hz'
  constructor
  · intro hs
    by_contra hn
    push Not at hn
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' ht hc (show (1/2:ℝ)∈Icc (m t) (m s) from ⟨hn,hs.le⟩)
    exact perfect_critical_never_hits_center x m s η hη hstate hmd hs.ne' z hz.1 hz'
  · intro hs
    have hh := (perfect_critical_square_decay x m s η hη hstate hmd).1
      (show s∈Ici s by simp) (show t∈Ici s from ht) ht
    dsimp at hh
    rw [hs,sub_self,zero_pow (by decide : (2:ℕ)≠0)] at hh
    nlinarith [sq_nonneg (m t-1/2)]

theorem perfect_critical_m_monotone (x m : ℝ → ℝ) (s η : ℝ)
    (hη : 0<η) (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t) :
    (m s<1/2 → MonotoneOn m (Ici s)) ∧ (1/2<m s → AntitoneOn m (Ici s)) := by
  constructor
  · intro hs a ha b hb hab
    rcases hab.eq_or_lt with he|hl
    · simp [he]
    apply (derivative_positive_endpoint m (fun t=>perfectMVel η 1 (x t) (m t)) a b hl
      (fun z hz=>(hmd z (le_trans ha hz.1)).continuousAt.continuousWithinAt)
      (fun z hz=>hmd z (le_trans ha hz.1.le)) ?_).le
    intro z hz
    have hzs := le_trans ha hz.1.le
    have hside := (perfect_critical_side x m s η z hη hstate hmd hzs).1 hs
    have h := hstate z hzs
    rw [perfect_critical_velocity]
    have hM : 0<M (m z) := by unfold M; exact mul_pos h.2.1 (sub_pos.mpr h.2.2)
    nlinarith only [mul_pos (mul_pos (mul_pos hη hM) (sub_pos.mpr h.1.2)) (sub_pos.mpr hside)]
  · intro hs a ha b hb hab
    rcases hab.eq_or_lt with he|hl
    · simp [he]
    apply (derivative_negative_endpoint m (fun t=>perfectMVel η 1 (x t) (m t)) a b hl
      (fun z hz=>(hmd z (le_trans ha hz.1)).continuousAt.continuousWithinAt)
      (fun z hz=>hmd z (le_trans ha hz.1.le)) ?_).le
    intro z hz
    have hzs := le_trans ha hz.1.le
    have hside := (perfect_critical_side x m s η z hη hstate hmd hzs).2.1 hs
    have h := hstate z hzs
    rw [perfect_critical_velocity]
    have hM : 0<M (m z) := by unfold M; exact mul_pos h.2.1 (sub_pos.mpr h.2.2)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη) hM) (sub_pos.mpr h.1.2)) (sub_pos.mpr hside)

theorem perfect_critical_m_limit (x m : ℝ → ℝ) (s η : ℝ)
    (hη : 0<η) (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t) :
    ∃ r, 0<r ∧ r<1 ∧ Tendsto m atTop (𝓝 r) ∧
      (m s<1/2 → m s≤r ∧ r≤1/2) ∧ (1/2<m s → 1/2≤r ∧ r≤m s) := by
  have hmono := perfect_critical_m_monotone x m s η hη hstate hmd
  rcases lt_trichotomy (m s) (1/2) with hl|he|hu
  · have hb : ∀ t≥s, m s≤m t ∧ m t≤1/2 := by
      intro t ht
      exact ⟨hmono.1 hl (show s∈Ici s by simp) ht ht, ((perfect_critical_side x m s η t hη hstate hmd ht).1 hl).le⟩
    obtain ⟨r,hr0,hr1,hr⟩ := monotone_tail_limit m s (m s) (1/2) (hmono.1 hl) hb
    exact ⟨r,lt_of_lt_of_le (hstate s le_rfl).2.1 hr0,by linarith,hr,fun _=>⟨hr0,hr1⟩,fun h=>by linarith⟩
  · refine ⟨1/2,by norm_num,by norm_num,?_,fun h=>by linarith,fun h=>by linarith⟩
    have hh : m =ᶠ[atTop] (fun _=> (1/2:ℝ)) := by
      filter_upwards [eventually_ge_atTop s] with t ht
      exact (perfect_critical_side x m s η t hη hstate hmd ht).2.2 he
    exact tendsto_const_nhds.congr' hh.symm
  · have hb : ∀ t≥s, 1/2≤m t ∧ m t≤m s := by
      intro t ht
      exact ⟨((perfect_critical_side x m s η t hη hstate hmd ht).2.1 hu).le,hmono.2 hu (show s∈Ici s by simp) ht ht⟩
    obtain ⟨r,hr0,hr1,hr⟩ := antitone_tail_limit m s (1/2) (m s) (hmono.2 hu) hb
    exact ⟨r,by linarith,lt_of_le_of_lt hr1 (hstate s le_rfl).2.2,hr,fun h=>by linarith,fun _=>⟨hr0,hr1⟩⟩

end
end ViramelisIV
#print axioms ViramelisIV.monotone_tail_limit
#print axioms ViramelisIV.antitone_tail_limit
#print axioms ViramelisIV.perfect_critical_side
#print axioms ViramelisIV.perfect_critical_m_monotone
#print axioms ViramelisIV.perfect_critical_m_limit
