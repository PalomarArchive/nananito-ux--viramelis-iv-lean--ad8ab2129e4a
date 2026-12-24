module
public import CoordinationClassification

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem entropy_left_strict_anti (p : ℝ) (hp : 0<p ∧ p<1) :
    StrictAntiOn (binaryEntropyGap p) (Ioo 0 p) := by
  intro a ha b hb hab
  have hd : ∀ t∈Icc a b,HasDerivAt (binaryEntropyGap p) ((t-p)/X t) t := by
    intro t ht
    exact entropy_deriv p t ⟨by linarith [ha.1,ht.1],by linarith [hb.2,hp.2,ht.2]⟩
  apply derivative_negative_endpoint _ _ a b hab (fun t ht=>(hd t ht).continuousAt.continuousWithinAt)
    (fun t ht=>hd t ⟨ht.1.le,ht.2.le⟩)
  intro z hz
  have hX : 0<X z := by unfold X; exact mul_pos (by linarith [ha.1,hz.1]) (by linarith [hb.2,hp.2,hz.2])
  exact div_neg_of_neg_of_pos (by linarith [hb.2,hz.2]) hX

theorem entropy_right_strict_mono (p : ℝ) (hp : 0<p ∧ p<1) :
    StrictMonoOn (binaryEntropyGap p) (Ioo p 1) := by
  intro a ha b hb hab
  have hd : ∀ t∈Icc a b,HasDerivAt (binaryEntropyGap p) ((t-p)/X t) t := by
    intro t ht
    exact entropy_deriv p t ⟨by linarith [hp.1,ha.1,ht.1],by linarith [hb.2,ht.2]⟩
  apply derivative_positive_endpoint _ _ a b hab (fun t ht=>(hd t ht).continuousAt.continuousWithinAt)
    (fun t ht=>hd t ⟨ht.1.le,ht.2.le⟩)
  intro z hz
  have hX : 0<X z := by unfold X; exact mul_pos (by linarith [hp.1,ha.1,hz.1]) (by linarith [hb.2,hz.2])
  exact div_pos (by linarith [ha.1,hz.1]) hX

theorem entropy_left_every_positive_level (p V : ℝ) (hp : 0<p ∧ p<1) (hV : 0<V) :
    ∃! y : ℝ, (0<y ∧ y<p) ∧ binaryEntropyGap p y=V := by
  obtain ⟨δ,hδ,hδb⟩ := entropy_sublevel_interior p V hp
  let a:=min (p/2) (δ/2)
  have ha : 0<a ∧ a<p := ⟨lt_min (by linarith [hp.1]) (by positivity),lt_of_le_of_lt (min_le_left _ _) (by linarith [hp.1])⟩
  have hsmall : X a<δ := by
    unfold X
    have h1 := min_le_right (p/2) (δ/2)
    have h2 : a≤δ/2 := h1
    nlinarith [sq_nonneg a]
  have hbig : V<binaryEntropyGap p a := by
    by_contra hn
    push Not at hn
    exact (not_le_of_gt hsmall) (hδb a ⟨ha.1,lt_trans ha.2 hp.2⟩ hn)
  have hcont : ContinuousOn (binaryEntropyGap p) (Icc a p) := by
    intro z hz
    exact (entropy_deriv p z ⟨lt_of_lt_of_le ha.1 hz.1,lt_of_le_of_lt hz.2 hp.2⟩).continuousAt.continuousWithinAt
  have hm : V∈Icc (binaryEntropyGap p p) (binaryEntropyGap p a) := by rw [entropy_self_zero]; exact ⟨hV.le,hbig.le⟩
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' ha.2.le hcont hm
  have hyp : y<p := by
    apply lt_of_le_of_ne hy.2
    intro he
    rw [he,entropy_self_zero] at hy'
    linarith
  refine ⟨y,⟨⟨lt_of_lt_of_le ha.1 hy.1,hyp⟩,hy'⟩,?_⟩
  intro z hz
  exact (entropy_left_strict_anti p hp).injOn (show z∈Ioo 0 p from hz.1)
    (show y∈Ioo 0 p from ⟨lt_of_lt_of_le ha.1 hy.1,hyp⟩) (hz.2.trans hy'.symm)

theorem entropy_right_every_positive_level (p V : ℝ) (hp : 0<p ∧ p<1) (hV : 0<V) :
    ∃! y : ℝ, (p<y ∧ y<1) ∧ binaryEntropyGap p y=V := by
  obtain ⟨δ,hδ,hδb⟩ := entropy_sublevel_interior p V hp
  let b:=1-min ((1-p)/2) (δ/2)
  have hb : p<b ∧ b<1 := by
    have h1 : 0<min ((1-p)/2) (δ/2) := lt_min (by linarith [hp.2]) (by positivity)
    have h2 := min_le_left ((1-p)/2) (δ/2)
    unfold b
    constructor <;> linarith [hp.2]
  have hsmall : X b<δ := by
    unfold X
    have h1 : 1-b≤δ/2 := by dsimp [b]; rw [sub_sub_cancel]; exact min_le_right _ _
    nlinarith [sq_nonneg (1-b)]
  have hbig : V<binaryEntropyGap p b := by
    by_contra hn
    push Not at hn
    exact (not_le_of_gt hsmall) (hδb b ⟨lt_trans hp.1 hb.1,hb.2⟩ hn)
  have hcont : ContinuousOn (binaryEntropyGap p) (Icc p b) := by
    intro z hz
    exact (entropy_deriv p z ⟨lt_of_lt_of_le hp.1 hz.1,lt_of_le_of_lt hz.2 hb.2⟩).continuousAt.continuousWithinAt
  have hm : V∈Icc (binaryEntropyGap p p) (binaryEntropyGap p b) := by rw [entropy_self_zero]; exact ⟨hV.le,hbig.le⟩
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hb.1.le hcont hm
  have hyp : p<y := by
    apply lt_of_le_of_ne hy.1
    intro he
    rw [← he,entropy_self_zero] at hy'
    linarith
  refine ⟨y,⟨⟨hyp,lt_of_le_of_lt hy.2 hb.2⟩,hy'⟩,?_⟩
  intro z hz
  exact (entropy_right_strict_mono p hp).injOn (show z∈Ioo p 1 from hz.1)
    (show y∈Ioo p 1 from ⟨hyp,lt_of_le_of_lt hy.2 hb.2⟩) (hz.2.trans hy'.symm)

end
end ViramelisIV
#print axioms ViramelisIV.entropy_left_strict_anti
#print axioms ViramelisIV.entropy_right_strict_mono
#print axioms ViramelisIV.entropy_left_every_positive_level
#print axioms ViramelisIV.entropy_right_every_positive_level
