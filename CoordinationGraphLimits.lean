module
public import CoordinationBasin

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem coord_stable_side (p q x y : ℝ)
    (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1) (hx : 0<x ∧ x<1)
    (hy : coordStable p q x y) :
    (x<p → q<y) ∧ (x=p → y=q) ∧ (p<x → y<q) := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    rcases hn.eq_or_lt with he|hl
    · have hh:=entropy_strict_min p x hp hx h.ne
      have hE:=hy.2.2
      rw [entropy_self_zero] at hh
      rw [he,entropy_self_zero] at hE
      linarith
    · exact (not_lt_of_ge hy.2.1) (mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr hl))
  constructor
  · intro he
    by_contra hn
    have hh := entropy_strict_min q y hq hy.1 hn
    have heq:=hy.2.2
    rw [he,entropy_self_zero] at heq
    rw [entropy_self_zero] at hh
    linarith
  · intro h
    by_contra hn
    push Not at hn
    rcases hn.eq_or_lt with he|hl
    · have hh:=entropy_strict_min p x hp hx h.ne'
      have hE:=hy.2.2
      rw [entropy_self_zero] at hh
      rw [← he,entropy_self_zero] at hE
      linarith
    · exact (not_lt_of_ge hy.2.1) (mul_pos (sub_pos.mpr h) (sub_pos.mpr hl))

theorem coordination_above_stable_graph (x y : ℝ→ℝ) (s γ p q g : ℝ)
    (hg : 0<γ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t)
    (hst : coordStable p q (x s) g) (hs : g<y s) :
    Tendsto x atTop (𝓝 1) ∧ Tendsto y atTop (𝓝 1) := by
  have hh := coord_stable_side p q (x s) g hp hq (hstate s le_rfl).1 hst
  have hy := (hstate s le_rfl).2
  have hsel := (coordination_selects_basin x y s γ p q hg hp hq hstate hxd hyd).1
  rcases lt_trichotomy (x s) p with hl|he|hu
  · have hqg := hh.1 hl
    have hqy := lt_trans hqg hs
    have h := entropy_right_strict_mono q hq (show g∈Ioo q 1 from ⟨hqg,hst.1.2⟩) (show y s∈Ioo q 1 from ⟨hqy,hy.2⟩) hs
    apply hsel (Or.inl ⟨?_,hqy⟩)
    unfold coordEntropyDifference
    linarith [hst.2.2]
  · have hqg := hh.2.1 he
    have hqy : q<y s := by linarith
    have h := entropy_strict_min q (y s) hq hy hqy.ne'
    apply hsel (Or.inl ⟨?_,hqy⟩)
    unfold coordEntropyDifference
    rw [he,entropy_self_zero,sub_zero]
    simpa [entropy_self_zero] using h
  · rcases lt_trichotomy (y s) q with hyl|hye|hyu
    · have hqg := hh.2.2 hu
      have h := entropy_left_strict_anti q hq (show g∈Ioo 0 q from ⟨hst.1.1,hqg⟩) (show y s∈Ioo 0 q from ⟨hy.1,hyl⟩) hs
      apply hsel (Or.inr ⟨?_,hu⟩)
      unfold coordEntropyDifference
      linarith [hst.2.2]
    · have h := entropy_strict_min p (x s) hp (hstate s le_rfl).1 hu.ne'
      apply hsel (Or.inr ⟨?_,hu⟩)
      unfold coordEntropyDifference
      rw [hye,entropy_self_zero,zero_sub]
      rw [entropy_self_zero] at h
      linarith
    · exact coordination_above_general x y s γ p q hg ⟨hu,hyu⟩ hstate hxd hyd

theorem coordination_below_stable_graph (x y : ℝ→ℝ) (s γ p q g : ℝ)
    (hg : 0<γ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t)
    (hst : coordStable p q (x s) g) (hs : y s<g) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  have hh := coord_stable_side p q (x s) g hp hq (hstate s le_rfl).1 hst
  have hy := (hstate s le_rfl).2
  have hsel := (coordination_selects_basin x y s γ p q hg hp hq hstate hxd hyd).2
  rcases lt_trichotomy (x s) p with hl|he|hu
  · rcases lt_trichotomy (y s) q with hyl|hye|hyu
    · exact coordination_below_general x y s γ p q hg ⟨hl,hyl⟩ hstate hxd hyd
    · have h := entropy_strict_min p (x s) hp (hstate s le_rfl).1 hl.ne
      apply hsel (Or.inr ⟨?_,hl⟩)
      unfold coordEntropyDifference
      rw [hye,entropy_self_zero,zero_sub]
      rw [entropy_self_zero] at h
      linarith
    · have hqg := hh.1 hl
      have h := entropy_right_strict_mono q hq (show y s∈Ioo q 1 from ⟨hyu,hy.2⟩) (show g∈Ioo q 1 from ⟨hqg,hst.1.2⟩) hs
      apply hsel (Or.inr ⟨?_,hl⟩)
      unfold coordEntropyDifference
      linarith [hst.2.2]
  · have hqg := hh.2.1 he
    have hqy : y s<q := by linarith
    have h := entropy_strict_min q (y s) hq hy hqy.ne
    apply hsel (Or.inl ⟨?_,hqy⟩)
    unfold coordEntropyDifference
    rw [he,entropy_self_zero,sub_zero]
    simpa [entropy_self_zero] using h
  · have hqg := hh.2.2 hu
    have hqy := lt_trans hs hqg
    have h := entropy_left_strict_anti q hq (show y s∈Ioo 0 q from ⟨hy.1,hqy⟩) (show g∈Ioo 0 q from ⟨hst.1.1,hqg⟩) hs
    apply hsel (Or.inl ⟨?_,hqy⟩)
    unfold coordEntropyDifference
    linarith [hst.2.2]

theorem coordination_stable_graph_exact_limits (x y : ℝ→ℝ) (s γ p q g : ℝ)
    (hg : 0<γ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t)
    (hst : coordStable p q (x s) g) :
    (g<y s → Tendsto x atTop (𝓝 1) ∧ Tendsto y atTop (𝓝 1)) ∧
    (y s<g → Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0)) ∧
    (y s=g → Tendsto x atTop (𝓝 p) ∧ Tendsto y atTop (𝓝 q)) := by
  refine ⟨coordination_above_stable_graph x y s γ p q g hg hp hq hstate hxd hyd hst,
    coordination_below_stable_graph x y s γ p q g hg hp hq hstate hxd hyd hst,?_⟩
  intro he
  rw [← he] at hst
  exact (coordination_general_classification x y s γ p q hg hp hq hstate hxd hyd).1 hst.2

end
end ViramelisIV
#print axioms ViramelisIV.coord_stable_side
#print axioms ViramelisIV.coordination_above_stable_graph
#print axioms ViramelisIV.coordination_below_stable_graph
#print axioms ViramelisIV.coordination_stable_graph_exact_limits
