module
public import EntropyBranches

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def coordStable (p q x y : ℝ) : Prop :=
  (0<y ∧ y<1) ∧ coordProduct p q x y≤0 ∧ binaryEntropyGap q y=binaryEntropyGap p x

theorem coordination_stable_graph (p q x : ℝ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (hx : 0<x ∧ x<1) : ∃! y,coordStable p q x y := by
  rcases lt_trichotomy x p with hl|he|hu
  · have hpos : 0<binaryEntropyGap p x := by
      have hh := entropy_strict_min p x hp hx hl.ne
      rwa [entropy_self_zero] at hh
    obtain ⟨y,hy,hyuniq⟩ := entropy_right_every_positive_level q (binaryEntropyGap p x) hq hpos
    refine ⟨y,⟨⟨lt_trans hq.1 hy.1.1,hy.1.2⟩,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl.le) (sub_nonneg.mpr hy.1.1.le),hy.2⟩,?_⟩
    intro z hz
    unfold coordStable at hz
    apply hyuniq z
    refine ⟨⟨?_,hz.1.2⟩,hz.2.2⟩
    have hge : q≤z := by
      by_contra hn
      push Not at hn
      have h := mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr hn)
      exact (not_lt_of_ge hz.2.1) h
    apply lt_of_le_of_ne hge
    intro he
    rw [← he,entropy_self_zero] at hz
    linarith [hz.2.2]
  · subst x
    refine ⟨q,⟨hq,by simp [coordProduct],by simp [entropy_self_zero]⟩,?_⟩
    intro z hz
    by_contra hn
    have hh := entropy_strict_min q z hq hz.1 hn
    have hz' := hz.2.2
    rw [entropy_self_zero] at hh hz'
    linarith
  · have hpos : 0<binaryEntropyGap p x := by
      have hh := entropy_strict_min p x hp hx hu.ne'
      rwa [entropy_self_zero] at hh
    obtain ⟨y,hy,hyuniq⟩ := entropy_left_every_positive_level q (binaryEntropyGap p x) hq hpos
    refine ⟨y,⟨⟨hy.1.1,lt_trans hy.1.2 hq.2⟩,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.le) (sub_nonpos.mpr hy.1.2.le),hy.2⟩,?_⟩
    intro z hz
    unfold coordStable at hz
    apply hyuniq z
    refine ⟨⟨hz.1.1,?_⟩,hz.2.2⟩
    have hle : z≤q := by
      by_contra hn
      push Not at hn
      have h := mul_pos (sub_pos.mpr hu) (sub_pos.mpr hn)
      exact (not_lt_of_ge hz.2.1) h
    apply lt_of_le_of_ne hle
    intro he
    rw [he,entropy_self_zero] at hz
    linarith [hz.2.2]

theorem coordination_stable_graph_is_strictly_decreasing (p q a b u v : ℝ)
    (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1) (hab : a<b)
    (hu : coordStable p q a u) (hv : coordStable p q b v) : v<u := by
  have side : ∀ x y, (0<x ∧ x<1) → coordStable p q x y →
      (x<p → q<y) ∧ (x=p → y=q) ∧ (p<x → y<q) := by
    intro x y hx hy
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
  have hsA:=side a u ha hu
  have hsB:=side b v hb hv
  rcases lt_trichotomy a p with hal|hae|hau
  · rcases lt_trichotomy b p with hbl|hbe|hbu
    · have hEntropy := entropy_left_strict_anti p hp (show a∈Ioo 0 p from ⟨ha.1,hal⟩) (show b∈Ioo 0 p from ⟨hb.1,hbl⟩) hab
      by_contra hn
      push Not at hn
      have hmono := (entropy_right_strict_mono q hq).monotoneOn
        (show u∈Ioo q 1 from ⟨hsA.1 hal,hu.1.2⟩) (show v∈Ioo q 1 from ⟨hsB.1 hbl,hv.1.2⟩) hn
      linarith [hu.2.2,hv.2.2]
    · rw [hsB.2.1 hbe]
      exact hsA.1 hal
    · exact lt_trans (hsB.2.2 hbu) (hsA.1 hal)
  · have hbu : p<b := by linarith
    rw [hsA.2.1 hae]
    exact hsB.2.2 hbu
  · have hbu := lt_trans hau hab
    have hEntropy := entropy_right_strict_mono p hp (show a∈Ioo p 1 from ⟨hau,ha.2⟩) (show b∈Ioo p 1 from ⟨hbu,hb.2⟩) hab
    by_contra hn
    push Not at hn
    have hanti := (entropy_left_strict_anti q hq).antitoneOn
      (show u∈Ioo 0 q from ⟨hu.1.1,hsA.2.2 hau⟩) (show v∈Ioo 0 q from ⟨hv.1.1,hsB.2.2 hbu⟩) hn
    linarith [hu.2.2,hv.2.2]

end
end ViramelisIV
#print axioms ViramelisIV.coordination_stable_graph
#print axioms ViramelisIV.coordination_stable_graph_is_strictly_decreasing
