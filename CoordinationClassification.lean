module
public import CoordinationSaddle

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem coordination_saddle_stays (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ) (hs : x s=p ∧ y s=q)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t) :
    ∀ t≥s,x t=p ∧ y t=q := by
  let R:=fun t=>(x t-p)^2+(y t-q)^2
  let V:=fun t=>Real.exp (-2*γ*t)*R t
  have hd : ∀ t≥s,HasDerivAt R (2*γ*coordProduct p q (x t) (y t)*(X (x t)+X (y t))) t := by
    intro t ht
    convert (((hxd t ht).sub_const p).pow 2).add (((hyd t ht).sub_const q).pow 2) using 1
    unfold coordProduct coordXVel
    ring
  have hv : ∀ t≥s,HasDerivAt V
    (Real.exp (-2*γ*t)*2*γ*(coordProduct p q (x t) (y t)*(X (x t)+X (y t))-R t)) t := by
    intro t ht
    convert (((hasDerivAt_id t).const_mul (-2*γ)).exp.mul (hd t ht)) using 1
    · funext z; simp [V]
    · simp [id_eq]; ring
  have hdrop : ∀ t≥s,coordProduct p q (x t) (y t)*(X (x t)+X (y t))≤R t := by
    intro t ht
    have hh := hstate t ht
    have hX : 0≤X (x t) ∧ X (x t)≤1 := by
      unfold X
      exact ⟨mul_nonneg hh.1.1.le (sub_nonneg.mpr hh.1.2.le),by nlinarith [sq_nonneg (x t)]⟩
    have hY : 0≤X (y t) ∧ X (y t)≤1 := by
      unfold X
      exact ⟨mul_nonneg hh.2.1.le (sub_nonneg.mpr hh.2.2.le),by nlinarith [sq_nonneg (y t)]⟩
    have hR : 0≤R t := by unfold R; positivity
    by_cases h : 0≤coordProduct p q (x t) (y t)
    · have h1 := mul_le_mul_of_nonneg_left (show X (x t)+X (y t)≤2 by linarith [hX.2,hY.2]) h
      have h2 : 2*coordProduct p q (x t) (y t)≤R t := by unfold coordProduct R; nlinarith [sq_nonneg (x t-p-(y t-q))]
      linarith
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (add_nonneg hX.1 hY.1)) hR
  intro t ht
  rcases ht.eq_or_lt with he|hl
  · simpa [he] using hs
  have hle := derivative_nonpositive_endpoint V _ s t hl
    (fun z hz=>(hv z hz.1).continuousAt.continuousWithinAt)
    (fun z hz=>hv z hz.1.le)
    (fun z hz=>mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hdrop z hz.1.le)))
  unfold V R at hle
  rw [hs.1,hs.2,sub_self,sub_self] at hle
  norm_num at hle
  have hsq : (x t-p)^2+(y t-q)^2≤0 := by
    by_contra hn
    exact (not_le_of_gt (mul_pos (Real.exp_pos _) (lt_of_not_ge hn))) hle
  constructor <;> nlinarith [sq_nonneg (x t-p),sq_nonneg (y t-q)]

theorem coordination_zero_level_stays_opposite (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (hs : coordProduct p q (x s) (y s)≤0)
    (hE : binaryEntropyGap q (y s)=binaryEntropyGap p (x s))
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t) :
    ∀ t≥s,coordProduct p q (x t) (y t)≤0 := by
  by_contra! h
  obtain ⟨t,ht,htp⟩ := h
  have hcont : ContinuousOn (fun z=>coordProduct p q (x z) (y z)) (Icc s t) :=
    fun z hz=>(coordination_product_derivative x y z γ p q (hxd z hz.1) (hyd z hz.1)).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht hcont (show (0:ℝ)∈Icc (coordProduct p q (x s) (y s)) (coordProduct p q (x t) (y t)) from ⟨hs,htp.le⟩)
  have he := coordination_entropy_difference_constant x y s γ p q hg hstate hxd hyd u hu.1
  rw [hE,sub_self] at he
  change (x u-p)*(y u-q)=0 at hu'
  have hu0 : x u=p ∧ y u=q := by
    rcases mul_eq_zero.mp hu' with hx|hy
    · have hx' := sub_eq_zero.mp hx
      rw [hx',entropy_self_zero,sub_zero] at he
      refine ⟨hx',?_⟩
      by_contra hn
      have hh := entropy_strict_min q (y u) hq (hstate u hu.1).2 hn
      rw [entropy_self_zero,he] at hh
      exact (lt_irrefl _) hh
    · have hy' := sub_eq_zero.mp hy
      rw [hy',entropy_self_zero,zero_sub,neg_eq_zero] at he
      refine ⟨?_,hy'⟩
      by_contra hn
      have hh := entropy_strict_min p (x u) hp (hstate u hu.1).1 hn
      rw [entropy_self_zero,he] at hh
      exact (lt_irrefl _) hh
  have hs' := coordination_saddle_stays x y u γ p q hg hu0
    (fun z hz=>hstate z (le_trans hu.1 hz))
    (fun z hz=>hxd z (le_trans hu.1 hz)) (fun z hz=>hyd z (le_trans hu.1 hz)) t hu.2
  rw [hs'.1,hs'.2,coordProduct,sub_self,sub_self,mul_zero] at htp
  exact (lt_irrefl _) htp

theorem coordination_general_classification (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t) :
    ((coordProduct p q (x s) (y s)≤0 ∧ binaryEntropyGap q (y s)=binaryEntropyGap p (x s)) →
        Tendsto x atTop (𝓝 p) ∧ Tendsto y atTop (𝓝 q)) ∧
    (¬(coordProduct p q (x s) (y s)≤0 ∧ binaryEntropyGap q (y s)=binaryEntropyGap p (x s)) →
      (Tendsto x atTop (𝓝 1) ∧ Tendsto y atTop (𝓝 1)) ∨
      (Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0))) := by
  constructor
  · intro hs
    exact coordination_non_aligned_limits x y s γ p q hg hp hq hstate hxd hyd
      (coordination_zero_level_stays_opposite x y s γ p q hg hp hq hs.1 hs.2 hstate hxd hyd)
  · intro hs
    have hpos : ∃ t≥s,0<coordProduct p q (x t) (y t) := by
      by_contra! hn
      exact hs ⟨hn s le_rfl,coordination_non_aligned_zero_invariant x y s γ p q hg hp hq hstate hxd hyd hn⟩
    obtain ⟨t,ht,htp⟩ := hpos
    unfold coordProduct at htp
    rcases mul_pos_iff.mp htp with h|h
    · exact Or.inl (coordination_above_general x y t γ p q hg ⟨sub_pos.mp h.1,sub_pos.mp h.2⟩
        (fun z hz=>hstate z (le_trans ht hz)) (fun z hz=>hxd z (le_trans ht hz)) (fun z hz=>hyd z (le_trans ht hz)))
    · exact Or.inr (coordination_below_general x y t γ p q hg ⟨sub_neg.mp h.1,sub_neg.mp h.2⟩
        (fun z hz=>hstate z (le_trans ht hz)) (fun z hz=>hxd z (le_trans ht hz)) (fun z hz=>hyd z (le_trans ht hz)))

end
end ViramelisIV
#print axioms ViramelisIV.coordination_saddle_stays
#print axioms ViramelisIV.coordination_zero_level_stays_opposite
#print axioms ViramelisIV.coordination_general_classification
