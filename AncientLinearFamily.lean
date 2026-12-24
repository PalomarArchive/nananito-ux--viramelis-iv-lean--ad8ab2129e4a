module
public import AncientLinearUnique
public import JointBoxAncientFamily

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ancient_linear_family_add (A : ℝ→ℝ) (D : ℝ→ShootingFullParams→L[ℝ] ℝ) (V : ShootingFullParams→ℝ→ℝ) (T β : ℝ)
    (hβ : 0<β) (hA : ∀ t<T,A t≤ -β)
    (hV : ∀ h,∃ B≥0,∀ t<T,|V h t|≤B)
    (hder : ∀ h,∀ t<T,HasDerivAt (V h) (A t*V h t+D t h) t) :
    ∀ h k,∀ t<T,V (h+k) t=V h t+V k t := by
  intro h k
  obtain ⟨B,hB,hVB⟩:=hV (h+k)
  obtain ⟨C,hC,hVC⟩:=hV h
  obtain ⟨E,hE,hVE⟩:=hV k
  apply ancient_linear_bounded_unique A (fun t=>D t (h+k)) (V (h+k)) (fun t=>V h t+V k t) T β B (C+E) hβ hB (add_nonneg hC hE) hA hVB
  · intro t ht
    exact (abs_add_le _ _).trans (add_le_add (hVC t ht) (hVE t ht))
  · exact hder (h+k)
  · intro t ht
    convert (hder h t ht).add (hder k t ht) using 1
    rw [map_add]
    ring

theorem ancient_linear_family_smul (A : ℝ→ℝ) (D : ℝ→ShootingFullParams→L[ℝ] ℝ) (V : ShootingFullParams→ℝ→ℝ) (T β : ℝ)
    (hβ : 0<β) (hA : ∀ t<T,A t≤ -β)
    (hV : ∀ h,∃ B≥0,∀ t<T,|V h t|≤B)
    (hder : ∀ h,∀ t<T,HasDerivAt (V h) (A t*V h t+D t h) t) :
    ∀ (c : ℝ) h,∀ t<T,V (c • h) t=c*V h t := by
  intro c h
  obtain ⟨B,hB,hVB⟩:=hV (c • h)
  obtain ⟨C,hC,hVC⟩:=hV h
  apply ancient_linear_bounded_unique A (fun t=>D t (c • h)) (V (c • h)) (fun t=>c*V h t) T β B (|c| * C) hβ hB (mul_nonneg (abs_nonneg _) hC) hA hVB
  · intro t ht
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hVC t ht) (abs_nonneg _)
  · exact hder (c • h)
  · intro t ht
    convert (hder h t ht).const_mul c using 1
    rw [map_smul]
    simp only [smul_eq_mul]
    ring

theorem ancient_linear_family_clm (A : ℝ→ℝ) (D : ℝ→ShootingFullParams→L[ℝ] ℝ) (V : ShootingFullParams→ℝ→ℝ) (T β : ℝ)
    (hβ : 0<β) (hA : ∀ t<T,A t≤ -β)
    (hV : ∀ h,∃ B≥0,∀ t<T,|V h t|≤B)
    (hder : ∀ h,∀ t<T,HasDerivAt (V h) (A t*V h t+D t h) t) :
    ∀ t<T,∃ L : ShootingFullParams→L[ℝ] ℝ,∀ h,L h=V h t := by
  intro t ht
  let L : ShootingFullParams→ₗ[ℝ] ℝ :=
    { toFun := fun h=>V h t
      map_add' := fun h k=>ancient_linear_family_add A D V T β hβ hA hV hder h k t ht
      map_smul' := fun c h=>ancient_linear_family_smul A D V T β hβ hA hV hder c h t ht }
  exact ⟨L.toContinuousLinearMap,fun _=>rfl⟩

end
end ViramelisIV
#print axioms ViramelisIV.ancient_linear_family_add
#print axioms ViramelisIV.ancient_linear_family_smul
#print axioms ViramelisIV.ancient_linear_family_clm
