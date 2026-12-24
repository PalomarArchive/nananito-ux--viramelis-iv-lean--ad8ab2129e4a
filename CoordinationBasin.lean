module
public import CoordinationStableGraph

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def coordEntropyDifference (p q x y : ℝ) : ℝ := binaryEntropyGap q y-binaryEntropyGap p x

theorem coordination_positive_entropy_y_side (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ) (hp : 0<p ∧ p<1)
    (hE : 0<coordEntropyDifference p q (x s) (y s))
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t)
    (t : ℝ) (ht : s≤t) :
    (q<y s → q<y t) ∧ (y s<q → y t<q) := by
  have hn : ∀ z≥s,y z≠q := by
    intro z hz he
    have hh := coordination_entropy_difference_constant x y s γ p q hg hstate hxd hyd z hz
    rw [he,entropy_self_zero,zero_sub] at hh
    unfold coordEntropyDifference at hE
    linarith [entropy_nonnegative p (x z) ⟨hp.1.le,hp.2.le⟩ (hstate z hz).1]
  have hc : ContinuousOn y (Icc s t) := fun z hz=>(hyd z hz.1).continuousAt.continuousWithinAt
  constructor
  · intro hs
    by_contra hb
    push Not at hb
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' ht hc (show q∈Icc (y t) (y s) from ⟨hb,hs.le⟩)
    exact hn z hz.1 hz'
  · intro hs
    by_contra hb
    push Not at hb
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc ht hc (show q∈Icc (y s) (y t) from ⟨hs.le,hb⟩)
    exact hn z hz.1 hz'

theorem coordination_negative_entropy_x_side (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ) (hq : 0<q ∧ q<1)
    (hE : coordEntropyDifference p q (x s) (y s)<0)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t)
    (t : ℝ) (ht : s≤t) :
    (p<x s → p<x t) ∧ (x s<p → x t<p) := by
  have hn : ∀ z≥s,x z≠p := by
    intro z hz he
    have hh := coordination_entropy_difference_constant x y s γ p q hg hstate hxd hyd z hz
    rw [he,entropy_self_zero,sub_zero] at hh
    unfold coordEntropyDifference at hE
    linarith [entropy_nonnegative q (y z) ⟨hq.1.le,hq.2.le⟩ (hstate z hz).2]
  have hc : ContinuousOn x (Icc s t) := fun z hz=>(hxd z hz.1).continuousAt.continuousWithinAt
  constructor
  · intro hs
    by_contra hb
    push Not at hb
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' ht hc (show p∈Icc (x t) (x s) from ⟨hb,hs.le⟩)
    exact hn z hz.1 hz'
  · intro hs
    by_contra hb
    push Not at hb
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc ht hc (show p∈Icc (x s) (x t) from ⟨hs.le,hb⟩)
    exact hn z hz.1 hz'

theorem coordination_selects_basin (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t) :
    ((0<coordEntropyDifference p q (x s) (y s) ∧ q<y s) ∨
     (coordEntropyDifference p q (x s) (y s)<0 ∧ p<x s) →
        Tendsto x atTop (𝓝 1) ∧ Tendsto y atTop (𝓝 1)) ∧
    ((0<coordEntropyDifference p q (x s) (y s) ∧ y s<q) ∨
     (coordEntropyDifference p q (x s) (y s)<0 ∧ x s<p) →
        Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0)) := by
  have hclass := (coordination_general_classification x y s γ p q hg hp hq hstate hxd hyd).2
  constructor
  · intro hs
    have hn : ¬ (coordProduct p q (x s) (y s)≤0 ∧ binaryEntropyGap q (y s)=binaryEntropyGap p (x s)) := by
      intro he
      rcases hs with h|h <;> unfold coordEntropyDifference at h <;> linarith [h.1,he.2]
    rcases hclass hn with h|h
    · exact h
    · exfalso
      rcases hs with hs|hs
      · have hv : q≤(0:ℝ) := ge_of_tendsto h.2 (by
          filter_upwards [eventually_ge_atTop s] with t ht
          exact ((coordination_positive_entropy_y_side x y s γ p q hg hp hs.1 hstate hxd hyd t ht).1 hs.2).le)
        linarith [hq.1]
      · have hv : p≤(0:ℝ) := ge_of_tendsto h.1 (by
          filter_upwards [eventually_ge_atTop s] with t ht
          exact ((coordination_negative_entropy_x_side x y s γ p q hg hq hs.1 hstate hxd hyd t ht).1 hs.2).le)
        linarith [hp.1]
  · intro hs
    have hn : ¬ (coordProduct p q (x s) (y s)≤0 ∧ binaryEntropyGap q (y s)=binaryEntropyGap p (x s)) := by
      intro he
      rcases hs with h|h <;> unfold coordEntropyDifference at h <;> linarith [h.1,he.2]
    rcases hclass hn with h|h
    · exfalso
      rcases hs with hs|hs
      · have hv : (1:ℝ)≤q := le_of_tendsto h.2 (by
          filter_upwards [eventually_ge_atTop s] with t ht
          exact ((coordination_positive_entropy_y_side x y s γ p q hg hp hs.1 hstate hxd hyd t ht).2 hs.2).le)
        linarith [hq.2]
      · have hv : (1:ℝ)≤p := le_of_tendsto h.1 (by
          filter_upwards [eventually_ge_atTop s] with t ht
          exact ((coordination_negative_entropy_x_side x y s γ p q hg hq hs.1 hstate hxd hyd t ht).2 hs.2).le)
        linarith [hp.2]
    · exact h

end
end ViramelisIV
#print axioms ViramelisIV.coordination_positive_entropy_y_side
#print axioms ViramelisIV.coordination_negative_entropy_x_side
#print axioms ViramelisIV.coordination_selects_basin
