module
public import CriticalTargets

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def coordXVel (γ c x y : ℝ) : ℝ := X x*(γ*y-c)

theorem symmetric_sum_derivative (x y : ℝ → ℝ) (t γ : ℝ)
    (hxd : HasDerivAt x (coordXVel γ (γ/2) (x t) (y t)) t)
    (hyd : HasDerivAt y (coordXVel γ (γ/2) (y t) (x t)) t) :
    HasDerivAt (fun z=>x z+y z-1) (γ*(x t+y t-1)*(x t+y t-2*x t*y t)/2) t := by
  convert (hxd.add hyd).sub_const 1 using 1
  unfold coordXVel
  exact (symmetric_coordination_sum (x t) (y t) γ).symm

theorem coordination_gap_bounds (x y : ℝ)
    (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1) :
    0≤x+y-2*x*y ∧ x+y-2*x*y≤2 ∧
    (x+y)*(2-(x+y))/2≤x+y-2*x*y := by
  have ha := mul_nonneg hx.1 (sub_nonneg.mpr hy.2)
  have hb := mul_nonneg hy.1 (sub_nonneg.mpr hx.2)
  have hc := mul_nonneg hx.1 hy.1
  exact ⟨by linarith,by linarith [hx.2,hy.2],by nlinarith [sq_nonneg (x-y)]⟩

theorem symmetric_sum_sign_preserved (x y : ℝ→ℝ) (s γ : ℝ)
    (hg : 0<γ) (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s, HasDerivAt x (coordXVel γ (γ/2) (x t) (y t)) t)
    (hyd : ∀ t≥s, HasDerivAt y (coordXVel γ (γ/2) (y t) (x t)) t)
    (t : ℝ) (ht : s≤t) :
    (1<x s+y s → 1<x t+y t) ∧ (x s+y s<1 → x t+y t<1) ∧
      (x s+y s=1 → x t+y t=1) := by
  let d := fun z=>x z+y z-1
  let K := fun z=>x z+y z-2*x z*y z
  have hd : ∀ t≥s,HasDerivAt d (γ*d t*K t/2) t := fun z hz=>symmetric_sum_derivative x y z γ (hxd z hz) (hyd z hz)
  have hk : ∀ z≥s,0≤K z ∧ K z≤2 := by
    intro z hz
    have hh := hstate z hz
    exact ⟨(coordination_gap_bounds (x z) (y z) ⟨hh.1.1.le,hh.1.2.le⟩ ⟨hh.2.1.le,hh.2.2.le⟩).1,
      (coordination_gap_bounds (x z) (y z) ⟨hh.1.1.le,hh.1.2.le⟩ ⟨hh.2.1.le,hh.2.2.le⟩).2.1⟩
  have hdsq : ∀ z≥s,HasDerivAt (fun z=>(d z)^2) (γ*K z*(d z)^2) z := by
    intro z hz
    convert (hd z hz).pow 2 using 1
    ring
  have hmono : MonotoneOn (fun z=>(d z)^2) (Ici s) := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with he|hl
    · simp [he]
    apply neg_le_neg_iff.mp
    apply derivative_nonpositive_endpoint (fun z=>-(d z)^2) _ a b hl
    · exact fun z hz=>(hdsq z (le_trans ha hz.1)).neg.continuousAt.continuousWithinAt
    · exact fun z hz=>(hdsq z (le_trans ha hz.1.le)).neg
    · intro z hz
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hg.le (hk z (le_trans ha hz.1.le)).1) (sq_nonneg _))
  have hanti : AntitoneOn (fun z=>Real.exp (-2*γ*z)*(d z)^2) (Ici s) := by
    have hder : ∀ z≥s, HasDerivAt (fun z=>Real.exp (-2*γ*z)*(d z)^2)
        (Real.exp (-2*γ*z)*γ*(K z-2)*(d z)^2) z := by
      intro z hz
      convert (((hasDerivAt_id z).const_mul (-2*γ)).exp.mul (hdsq z hz)) using 1
      · funext u; simp
      · simp only [id_eq]; ring
    intro a ha b hb hab
    rcases hab.eq_or_lt with he|hl
    · simp [he]
    apply derivative_nonpositive_endpoint _ _ a b hl
    · exact fun z hz=>(hder z (le_trans ha hz.1)).continuousAt.continuousWithinAt
    · exact fun z hz=>hder z (le_trans ha hz.1.le)
    · intro z hz
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hg.le)
        (sub_nonpos.mpr (hk z (le_trans ha hz.1.le)).2)) (sq_nonneg _)
  have hnever : d s≠0 → ∀ u≥s,d u≠0 := by
    intro hs u hu he
    have hh := hmono (show s∈Ici s by simp) hu hu
    change (d s)^2≤(d u)^2 at hh
    rw [he,zero_pow (by decide : (2:ℕ)≠0)] at hh
    exact (not_le_of_gt (sq_pos_of_ne_zero hs)) hh
  have hc : ContinuousOn d (Icc s t) := fun z hz=>(hd z hz.1).continuousAt.continuousWithinAt
  constructor
  · intro hs
    have hs' : 0<d s := by dsimp [d]; linarith
    by_contra hn
    push Not at hn
    have ht' : d t≤0 := by dsimp [d]; linarith
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' ht hc (show (0:ℝ)∈Icc (d t) (d s) from ⟨ht',hs'.le⟩)
    exact hnever hs'.ne' z hz.1 hz'
  constructor
  · intro hs
    have hs' : d s<0 := by dsimp [d]; linarith
    by_contra hn
    push Not at hn
    have ht' : 0≤d t := by dsimp [d]; linarith
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc ht hc (show (0:ℝ)∈Icc (d s) (d t) from ⟨hs'.le,ht'⟩)
    exact hnever hs'.ne z hz.1 hz'
  · intro hs
    have hs' : d s=0 := by dsimp [d]; linarith
    have hh := hanti (show s∈Ici s by simp) ht ht
    change Real.exp (-2*γ*t)*(d t)^2≤Real.exp (-2*γ*s)*(d s)^2 at hh
    rw [hs',zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hh
    have hd0 : d t=0 := by
      by_contra hn
      exact (not_le_of_gt (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hn))) hh
    dsimp [d] at hd0
    linarith

end
end ViramelisIV
#print axioms ViramelisIV.symmetric_sum_derivative
#print axioms ViramelisIV.coordination_gap_bounds
#print axioms ViramelisIV.symmetric_sum_sign_preserved
