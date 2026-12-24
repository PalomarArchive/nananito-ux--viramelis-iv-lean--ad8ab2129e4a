module
public import CoordinationAligned

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem coordination_non_aligned_limits (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t)
    (hn : ∀ t≥s,coordProduct p q (x t) (y t)≤0) :
    Tendsto x atTop (𝓝 p) ∧ Tendsto y atTop (𝓝 q) := by
  let V:=fun z=>binaryEntropyGap p (x z)+binaryEntropyGap q (y z)
  have hV : ∀ t≥s,HasDerivAt V (2*γ*coordProduct p q (x t) (y t)) t :=
    fun t ht=>coordination_entropy_sum_derivative x y t γ p q (hstate t ht).1 (hstate t ht).2 (hxd t ht) (hyd t ht)
  have hb : ∀ t≥s,V t≤V s := by
    intro t ht
    rcases ht.eq_or_lt with he|hl
    · simp [he]
    apply derivative_nonpositive_endpoint V _ s t hl
      (fun z hz=>(hV z hz.1).continuousAt.continuousWithinAt)
      (fun z hz=>hV z hz.1.le)
    intro z hz
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hn z hz.1.le)
  obtain ⟨δx,hδx,hδxb⟩ := entropy_sublevel_interior p (V s) hp
  obtain ⟨δy,hδy,hδyb⟩ := entropy_sublevel_interior q (V s) hq
  have hxlow : ∀ t≥s,δx≤X (x t) := by
    intro t ht
    apply hδxb (x t) (hstate t ht).1
    have hh := hb t ht
    dsimp [V] at hh
    linarith [entropy_nonnegative q (y t) ⟨hq.1.le,hq.2.le⟩ (hstate t ht).2]
  have hylow : ∀ t≥s,δy≤X (y t) := by
    intro t ht
    apply hδyb (y t) (hstate t ht).2
    have hh := hb t ht
    dsimp [V] at hh
    linarith [entropy_nonnegative p (x t) ⟨hp.1.le,hp.2.le⟩ (hstate t ht).1]
  let W := fun z=> -coordProduct p q (x z) (y z)
  let W' := fun t=> -γ*(X (x t)*(y t-q)^2+X (y t)*(x t-p)^2)
  have hW : ∀ t≥s,HasDerivAt W (W' t) t := by
    intro t ht
    convert (coordination_product_derivative x y t γ p q (hxd t ht) (hyd t ht)).neg using 1
    unfold W'
    ring
  have hWb : ∀ t≥s,0≤W t := fun t ht=>neg_nonneg.mpr (hn t ht)
  obtain ⟨Cx,hCx,hCxb⟩ := coordXVel_bound γ (γ*q)
  obtain ⟨Cy,hCy,hCyb⟩ := coordXVel_bound γ (γ*p)
  have hdropx : ∀ t≥s,W' t≤ -(γ*δy)*(x t-p)^2 := by
    intro t ht
    have hx : 0≤X (x t) := le_trans hδx.le (hxlow t ht)
    have h1 := mul_nonneg hx (sq_nonneg (y t-q))
    have h2 := mul_le_mul_of_nonneg_right (hylow t ht) (sq_nonneg (x t-p))
    have h3 := mul_le_mul_of_nonneg_left (show δy*(x t-p)^2≤X (x t)*(y t-q)^2+X (y t)*(x t-p)^2 by linarith) hg.le
    unfold W'
    linarith
  have hdropy : ∀ t≥s,W' t≤ -(γ*δx)*(y t-q)^2 := by
    intro t ht
    have hy : 0≤X (y t) := le_trans hδy.le (hylow t ht)
    have h1 := mul_nonneg hy (sq_nonneg (x t-p))
    have h2 := mul_le_mul_of_nonneg_right (hxlow t ht) (sq_nonneg (y t-q))
    have h3 := mul_le_mul_of_nonneg_left (show δx*(y t-q)^2≤X (x t)*(y t-q)^2+X (y t)*(x t-p)^2 by linarith) hg.le
    unfold W'
    linarith
  exact ⟨lyapunov_quadratic_convergence x W (fun t=>coordXVel γ (γ*q) (x t) (y t)) W' s p (γ*δy) Cx 0
      (mul_pos hg hδy) hCx hxd hW
      (fun t ht=>hCxb _ _ (hstate t ht).1.1.le (hstate t ht).1.2.le (hstate t ht).2.1.le (hstate t ht).2.2.le) hWb hdropx,
    lyapunov_quadratic_convergence y W (fun t=>coordXVel γ (γ*p) (y t) (x t)) W' s q (γ*δx) Cy 0
      (mul_pos hg hδx) hCy hyd hW
      (fun t ht=>hCyb _ _ (hstate t ht).2.1.le (hstate t ht).2.2.le (hstate t ht).1.1.le (hstate t ht).1.2.le) hWb hdropy⟩

theorem coordination_entropy_difference_constant (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t)
    (t : ℝ) (ht : s≤t) :
    binaryEntropyGap q (y t)-binaryEntropyGap p (x t)=
      binaryEntropyGap q (y s)-binaryEntropyGap p (x s) := by
  have hd : ∀ t≥s,HasDerivAt (fun z=>binaryEntropyGap q (y z)-binaryEntropyGap p (x z)) 0 t := by
    intro t ht
    have h := coordination_entropy_derivative x y t γ (γ*q) (γ*p) hg (hstate t ht).1 (hstate t ht).2 (hxd t ht) (hyd t ht)
    simpa [hg.ne'] using h
  rcases ht.eq_or_lt with he|hl
  · simp [he]
  exact derivative_zero_endpoint_eq _ s t hl (fun z hz=>(hd z hz.1).continuousAt.continuousWithinAt) (fun z hz=>hd z hz.1.le)

theorem coordination_non_aligned_zero_invariant (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t)
    (hn : ∀ t≥s,coordProduct p q (x t) (y t)≤0) :
    binaryEntropyGap q (y s)=binaryEntropyGap p (x s) := by
  have h := coordination_non_aligned_limits x y s γ p q hg hp hq hstate hxd hyd hn
  have hx := (entropy_deriv p p hp).continuousAt.tendsto.comp h.1
  have hy := (entropy_deriv q q hq).continuousAt.tendsto.comp h.2
  have hdiff : Tendsto (fun t=>binaryEntropyGap q (y t)-binaryEntropyGap p (x t)) atTop (𝓝 0) := by
    simpa [entropy_self_zero] using hy.sub hx
  have hc : Tendsto (fun t=>binaryEntropyGap q (y t)-binaryEntropyGap p (x t)) atTop
      (𝓝 (binaryEntropyGap q (y s)-binaryEntropyGap p (x s))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop s] with t ht
    exact (coordination_entropy_difference_constant x y s γ p q hg hstate hxd hyd t ht).symm
  have h := tendsto_nhds_unique hdiff hc
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.coordination_non_aligned_limits
#print axioms ViramelisIV.coordination_entropy_difference_constant
#print axioms ViramelisIV.coordination_non_aligned_zero_invariant
