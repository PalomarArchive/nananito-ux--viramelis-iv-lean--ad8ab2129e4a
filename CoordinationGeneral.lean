module
public import CoordinationExact

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def coordProduct (p q : ℝ) (x y : ℝ) : ℝ := (x-p)*(y-q)

theorem coordination_product_derivative (x y : ℝ→ℝ) (t γ p q : ℝ)
    (hxd : HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t) :
    HasDerivAt (fun z=>coordProduct p q (x z) (y z))
      (γ*(X (x t)*(y t-q)^2+X (y t)*(x t-p)^2)) t := by
  convert (hxd.sub_const p).mul (hyd.sub_const q) using 1
  · rfl
  · unfold coordXVel
    ring

theorem coordination_product_monotone (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ) (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t) :
    MonotoneOn (fun z=>coordProduct p q (x z) (y z)) (Ici s) := by
  have hd : ∀ t≥s,HasDerivAt (fun z=>coordProduct p q (x z) (y z))
      (γ*(X (x t)*(y t-q)^2+X (y t)*(x t-p)^2)) t :=
    fun t ht=>coordination_product_derivative x y t γ p q (hxd t ht) (hyd t ht)
  intro a ha b hb hab
  rcases hab.eq_or_lt with he|hl
  · simp [he]
  apply neg_le_neg_iff.mp
  apply derivative_nonpositive_endpoint (fun z=> -coordProduct p q (x z) (y z)) _ a b hl
  · exact fun z hz=>(hd z (le_trans ha hz.1)).neg.continuousAt.continuousWithinAt
  · exact fun z hz=>(hd z (le_trans ha hz.1.le)).neg
  · intro z hz
    have hh := hstate z (le_trans ha hz.1.le)
    have hX : 0≤X (x z) := by unfold X; exact mul_nonneg hh.1.1.le (sub_nonneg.mpr hh.1.2.le)
    have hY : 0≤X (y z) := by unfold X; exact mul_nonneg hh.2.1.le (sub_nonneg.mpr hh.2.2.le)
    exact neg_nonpos.mpr (mul_nonneg hg.le (add_nonneg (mul_nonneg hX (sq_nonneg _)) (mul_nonneg hY (sq_nonneg _))))

theorem coordination_aligned_signs (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ) (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t)
    (t : ℝ) (ht : s≤t) :
    (p<x s ∧ q<y s → p<x t ∧ q<y t) ∧ (x s<p ∧ y s<q → x t<p ∧ y t<q) := by
  have hm := coordination_product_monotone x y s γ p q hg hstate hxd hyd
  have hpos : 0<coordProduct p q (x s) (y s) → ∀ z≥s,0<coordProduct p q (x z) (y z) := by
    intro hs z hz
    exact lt_of_lt_of_le hs (hm (show s∈Ici s by simp) hz hz)
  have hc : ContinuousOn x (Icc s t) := fun z hz=>(hxd z hz.1).continuousAt.continuousWithinAt
  constructor
  · intro hs
    have hps : 0<coordProduct p q (x s) (y s) := mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
    have hx : p<x t := by
      by_contra hn
      push Not at hn
      obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' ht hc (show p∈Icc (x t) (x s) from ⟨hn,hs.1.le⟩)
      have hh := hpos hps z hz.1
      unfold coordProduct at hh
      rw [hz',sub_self,zero_mul] at hh
      exact (lt_irrefl _) hh
    have hp := hpos hps t ht
    unfold coordProduct at hp
    exact ⟨hx,sub_pos.mp ((mul_pos_iff.mp hp).elim (fun h=>h.2) (fun h=>False.elim ((not_lt_of_ge (sub_nonneg.mpr hx.le)) h.1)))⟩
  · intro hs
    have hps : 0<coordProduct p q (x s) (y s) := mul_pos_of_neg_of_neg (sub_neg.mpr hs.1) (sub_neg.mpr hs.2)
    have hx : x t<p := by
      by_contra hn
      push Not at hn
      obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc ht hc (show p∈Icc (x s) (x t) from ⟨hs.1.le,hn⟩)
      have hh := hpos hps z hz.1
      unfold coordProduct at hh
      rw [hz',sub_self,zero_mul] at hh
      exact (lt_irrefl _) hh
    have hp := hpos hps t ht
    unfold coordProduct at hp
    exact ⟨hx,sub_neg.mp ((mul_pos_iff.mp hp).elim (fun h=>False.elim ((not_lt_of_ge (sub_nonpos.mpr hx.le)) h.1)) (fun h=>h.2))⟩

theorem coordination_entropy_sum_derivative (x y : ℝ→ℝ) (t γ p q : ℝ)
    (hx : 0<x t ∧ x t<1) (hy : 0<y t ∧ y t<1)
    (hxd : HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t) :
    HasDerivAt (fun z=>binaryEntropyGap p (x z)+binaryEntropyGap q (y z))
      (2*γ*coordProduct p q (x t) (y t)) t := by
  convert (entropy_derivative_along x t p (γ*y t-γ*q) hx hxd).add
      (entropy_derivative_along y t q (γ*x t-γ*p) hy hyd) using 1
  unfold coordProduct
  ring

end
end ViramelisIV
#print axioms ViramelisIV.coordination_product_derivative
#print axioms ViramelisIV.coordination_product_monotone
#print axioms ViramelisIV.coordination_aligned_signs
#print axioms ViramelisIV.coordination_entropy_sum_derivative
