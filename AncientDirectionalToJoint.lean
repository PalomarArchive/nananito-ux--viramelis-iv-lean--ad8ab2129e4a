module
public import LipschitzLineFrechet

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ancient_linear_directional_to_joint (Y : ShootingFullParams→ℝ→ℝ) (A : ℝ→ℝ)
    (D : ℝ→ShootingFullParams→L[ℝ] ℝ) (p : ShootingFullParams) (T β r K : ℝ)
    (hβ : 0<β) (hr : 0<r) (hK : 0≤K)
    (hA : ∀ t<T,A t≤ -β)
    (hLip : ∀ x∈closedBall p r,∀ y∈closedBall p r,∀ t<T,|Y x t-Y y t|≤K*dist x y)
    (hdir : ∀ h,∃ v : ℝ→ℝ,∃ B≥0,(∀ t<T,|v t|≤B) ∧
        (∀ t<T,HasDerivAt (fun z:ℝ=>Y (p+z • h) t) (v t) 0) ∧
        ∀ t<T,HasDerivAt v (A t*v t+D t h) t) :
    ∀ t<T,∃ L : ShootingFullParams→L[ℝ] ℝ,HasFDerivAt (fun x=>Y x t) L p := by
  choose V B hB hVB hVL hVd using hdir
  have hb : ∀ h,∃ b≥0,∀ t<T,|V h t|≤b := fun h=>⟨B h,hB h,hVB h⟩
  intro t ht
  obtain ⟨L,hL⟩:=ancient_linear_family_clm A D V T β hβ hA hb hVd t ht
  refine ⟨L,finite_dimensional_lipschitz_line_to_fderiv (fun x=>Y x t) p L r K hr hK (fun x hx y hy=>hLip x hx y hy t ht) ?_⟩
  intro h
  rw [hL h]
  exact hVL h t ht

end
end ViramelisIV
#print axioms ViramelisIV.ancient_linear_directional_to_joint
