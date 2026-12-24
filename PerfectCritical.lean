module
public import PerfectThresholds
public import DynamicsLogitLimit

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem perfect_critical_velocity (η x m : ℝ) :
    perfectMVel η 1 x m = -η*M m*(1-x)*(m-1/2) := by
  unfold perfectMVel activeB
  ring

theorem perfect_critical_square_decay (x m : ℝ → ℝ) (s η : ℝ)
    (hη : 0<η) (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t) :
    AntitoneOn (fun t=>(m t-1/2)^2) (Ici s) ∧
    MonotoneOn (fun t=>Real.exp (2*η*t)*(m t-1/2)^2) (Ici s) := by
  have hd : ∀ t≥s, HasDerivAt (fun z=>(m z-1/2)^2)
      (-2*η*M (m t)*(1-x t)*(m t-1/2)^2) t := by
    intro t ht
    convert ((hmd t ht).sub_const (1/2)).pow 2 using 1
    rw [perfect_critical_velocity]
    ring
  have hb : ∀ t≥s, 0≤M (m t) * (1-x t) ∧ M (m t)*(1-x t)≤1 := by
    intro t ht
    obtain ⟨⟨hx0,hx1⟩,⟨hm0,hm1⟩⟩ := hstate t ht
    have hM : 0≤M (m t) ∧ M (m t)≤1 := by
      unfold M
      constructor
      · exact mul_nonneg hm0.le (by linarith)
      · nlinarith [sq_nonneg (m t)]
    exact ⟨mul_nonneg hM.1 (by linarith),by nlinarith [mul_nonneg hM.1 hx0.le]⟩
  constructor
  · intro a ha b hb' hab
    rcases hab.eq_or_lt with he|hl
    · simp [he]
    apply derivative_nonpositive_endpoint _ _ a b hl
    · exact fun t ht=>(hd t (le_trans ha ht.1)).continuousAt.continuousWithinAt
    · exact fun t ht=>hd t (le_trans ha ht.1.le)
    · intro t ht
      have hh := (hb t (le_trans ha ht.1.le)).1
      have h := mul_nonneg (mul_nonneg (mul_nonneg (show 0≤2*η by positivity)
        (show 0≤M (m t) by unfold M; exact mul_nonneg (hstate t (le_trans ha ht.1.le)).2.1.le (by linarith [(hstate t (le_trans ha ht.1.le)).2.2]))) (show 0≤1-x t by linarith [(hstate t (le_trans ha ht.1.le)).1.2])) (sq_nonneg (m t-1/2))
      linarith
  · have hde : ∀ t≥s, HasDerivAt (fun z=>Real.exp (2*η*z)*(m z-1/2)^2)
        (Real.exp (2*η*t)*(2*η*(1-M (m t)*(1-x t))*(m t-1/2)^2)) t := by
      intro t ht
      convert (((hasDerivAt_id t).const_mul (2*η)).exp.mul (hd t ht)) using 1
      · funext z; simp
      · simp only [id_eq]; ring
    intro a ha b hb' hab
    rcases hab.eq_or_lt with he|hl
    · simp [he]
    apply neg_le_neg_iff.mp
    apply derivative_nonpositive_endpoint (fun t=> -(Real.exp (2*η*t)*(m t-1/2)^2)) _ a b hl
    · exact fun t ht=>(hde t (le_trans ha ht.1)).neg.continuousAt.continuousWithinAt
    · exact fun t ht=>(hde t (le_trans ha ht.1.le)).neg
    · intro t ht
      have hh := (hb t (le_trans ha ht.1.le)).2
      exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (mul_nonneg
        (mul_nonneg (by positivity) (sub_nonneg.mpr hh)) (sq_nonneg _)))

theorem perfect_critical_never_hits_center (x m : ℝ → ℝ) (s η : ℝ)
    (hη : 0<η) (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t)
    (hne : m s≠1/2) (t : ℝ) (ht : s≤t) : m t≠1/2 := by
  intro he
  have hh := (perfect_critical_square_decay x m s η hη hstate hmd).2
    (show s∈Ici s by simp) (show t∈Ici s from ht) ht
  dsimp at hh
  rw [he,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hh
  exact (not_le_of_gt (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))) hh

end
end ViramelisIV
#print axioms ViramelisIV.perfect_critical_velocity
#print axioms ViramelisIV.perfect_critical_square_decay
#print axioms ViramelisIV.perfect_critical_never_hits_center
