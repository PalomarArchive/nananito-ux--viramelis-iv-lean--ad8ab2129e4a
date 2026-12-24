module
public import CoordinationGraphLimits

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def coordStableGraphFun (p q : ℝ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1) (x : ℝ) : ℝ :=
  if hx : 0<x ∧ x<1 then Classical.choose (coordination_stable_graph p q x hp hq hx).exists else q

theorem coordStableGraphFun_valid (p q : ℝ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (x : ℝ) (hx : 0<x ∧ x<1) : coordStable p q x (coordStableGraphFun p q hp hq x) := by
  unfold coordStableGraphFun
  rw [dite_eq_left hx]
  exact Classical.choose_spec (coordination_stable_graph p q x hp hq hx).exists

theorem coordStableGraphFun_left_limit (p q : ℝ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1) :
    Tendsto (coordStableGraphFun p q hp hq) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases hqa : a≤q
    · have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, x<p :=
        nhdsWithin_le_nhds (Iio_mem_nhds hp.1 : Iio p ∈ 𝓝 (0:ℝ))
      filter_upwards [hsmall,self_mem_nhdsWithin] with x hxp hx0
      have hx : 0<x ∧ x<1 := ⟨hx0,lt_trans hxp hp.2⟩
      have hs := coordStableGraphFun_valid p q hp hq x hx
      exact lt_of_le_of_lt hqa ((coord_stable_side p q x _ hp hq hx hs).1 hxp)
    · have hqa' : q<a := lt_of_not_ge hqa
      obtain ⟨δ,hδ,hδb⟩ := entropy_sublevel_interior p (binaryEntropyGap q a) hp
      have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, x<min p δ :=
        nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hp.1 hδ) : Iio (min p δ) ∈ 𝓝 (0:ℝ))
      filter_upwards [hsmall,self_mem_nhdsWithin] with x hxp hx0
      have hxp' := (lt_min_iff.mp hxp).1
      have hxδ := (lt_min_iff.mp hxp).2
      have hx : 0<x ∧ x<1 := ⟨hx0,lt_trans hxp' hp.2⟩
      let g:=coordStableGraphFun p q hp hq x
      have hs : coordStable p q x g := coordStableGraphFun_valid p q hp hq x hx
      have hqg := (coord_stable_side p q x g hp hq hx hs).1 hxp'
      by_contra hn
      push Not at hn
      have hE := (entropy_right_strict_mono q hq).monotoneOn
        (show g∈Ioo q 1 from ⟨hqg,hs.1.2⟩) (show a∈Ioo q 1 from ⟨hqa',ha⟩) hn
      have hX := hδb x hx (by linarith [hs.2.2])
      unfold X at hX
      nlinarith [sq_nonneg x]
  · intro a ha
    have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, x<1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1) : Iio 1 ∈ 𝓝 (0:ℝ))
    filter_upwards [hsmall,self_mem_nhdsWithin] with x hx1 hx0
    exact lt_trans (coordStableGraphFun_valid p q hp hq x ⟨hx0,hx1⟩).1.2 ha

theorem coordStableGraphFun_right_limit (p q : ℝ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1) :
    Tendsto (coordStableGraphFun p q hp hq) (𝓝[<] 1) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hsmall : ∀ᶠ x : ℝ in 𝓝[<] 1, 0<x :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1) : Ioi 0 ∈ 𝓝 (1:ℝ))
    filter_upwards [hsmall,self_mem_nhdsWithin] with x hx0 hx1
    exact lt_trans ha (coordStableGraphFun_valid p q hp hq x ⟨hx0,hx1⟩).1.1
  · intro a ha
    by_cases hqa : q≤a
    · have hsmall : ∀ᶠ x : ℝ in 𝓝[<] 1,p<x :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hp.2 : Ioi p ∈ 𝓝 (1:ℝ))
      filter_upwards [hsmall,self_mem_nhdsWithin] with x hxp hx1
      have hx : 0<x ∧ x<1 := ⟨lt_trans hp.1 hxp,hx1⟩
      have hs := coordStableGraphFun_valid p q hp hq x hx
      exact lt_of_lt_of_le ((coord_stable_side p q x _ hp hq hx hs).2.2 hxp) hqa
    · have hqa' : a<q := lt_of_not_ge hqa
      obtain ⟨δ,hδ,hδb⟩ := entropy_sublevel_interior p (binaryEntropyGap q a) hp
      have hsmall : ∀ᶠ x : ℝ in 𝓝[<] 1,max p (1-δ)<x :=
        nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt hp.2 (by linarith)) : Ioi (max p (1-δ)) ∈ 𝓝 (1:ℝ))
      filter_upwards [hsmall,self_mem_nhdsWithin] with x hxp hx1
      have hxp' := (max_lt_iff.mp hxp).1
      have hxδ := (max_lt_iff.mp hxp).2
      have hx : 0<x ∧ x<1 := ⟨lt_trans hp.1 hxp',hx1⟩
      let g:=coordStableGraphFun p q hp hq x
      have hs : coordStable p q x g := coordStableGraphFun_valid p q hp hq x hx
      have hqg := (coord_stable_side p q x g hp hq hx hs).2.2 hxp'
      by_contra hn
      push Not at hn
      have hE := (entropy_left_strict_anti q hq).antitoneOn
        (show a∈Ioo 0 q from ⟨ha,hqa'⟩) (show g∈Ioo 0 q from ⟨hs.1.1,hqg⟩) hn
      have hX := hδb x hx (by linarith [hs.2.2])
      unfold X at hX
      nlinarith [sq_nonneg (1-x)]

end
end ViramelisIV
#print axioms ViramelisIV.coordStableGraphFun_valid
#print axioms ViramelisIV.coordStableGraphFun_left_limit
#print axioms ViramelisIV.coordStableGraphFun_right_limit
