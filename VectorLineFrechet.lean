module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import LipschitzLineFrechet

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem finite_dimensional_lipschitz_vector_line_to_fderiv (f : ShootingFullParams→(ℝ×ℝ)) (p : ShootingFullParams)
    (L : ShootingFullParams→L[ℝ] (ℝ×ℝ)) (r K : ℝ) (hr : 0<r) (hK : 0≤K)
    (hLip : ∀ x∈closedBall p r,∀ y∈closedBall p r,‖f x-f y‖≤K*dist x y)
    (hline : ∀ v,HasDerivAt (fun a:ℝ=>f (p+a • v)) (L v) 0) : HasFDerivAt f L p := by
  let L1:=(ContinuousLinearMap.fst ℝ ℝ ℝ).comp L
  let L2:=(ContinuousLinearMap.snd ℝ ℝ ℝ).comp L
  have h1 : HasFDerivAt (fun x=>(f x).1) L1 p := by
    apply finite_dimensional_lipschitz_line_to_fderiv _ p L1 r K hr hK
    · intro x hx y hy
      have hh := hLip x hx y hy
      change max |(f x).1-(f y).1| |(f x).2-(f y).2|≤K*dist x y at hh
      exact (le_max_left _ _).trans hh
    · intro v
      exact (hline v).fst
  have h2 : HasFDerivAt (fun x=>(f x).2) L2 p := by
    apply finite_dimensional_lipschitz_line_to_fderiv _ p L2 r K hr hK
    · intro x hx y hy
      have hh := hLip x hx y hy
      change max |(f x).1-(f y).1| |(f x).2-(f y).2|≤K*dist x y at hh
      exact (le_max_right _ _).trans hh
    · intro v
      exact (hline v).snd
  have hh := h1.prodMk h2
  have hL : L1.prod L2=L := by apply ContinuousLinearMap.ext; intro v; rfl
  rw [hL] at hh
  exact hh

end
end ViramelisIV
#print axioms ViramelisIV.finite_dimensional_lipschitz_vector_line_to_fderiv
