module
public import GhostSmoothGap

@[expose] public section


open Set MeasureTheory
namespace ViramelisIV
noncomputable section

theorem smooth_density_curve_bounds (p : GhostPlane→ℝ) (hp : SmoothTriangleDensity p) (lam z : ℝ) :
    0≤(∫ x in ghostHalfspace lam z,p x) ∧ (∫ x in ghostHalfspace lam z,p x)≤1 := by
  obtain ⟨_,hpos,hI,hm,_⟩ := hp
  constructor
  · exact setIntegral_nonneg (ghostHalfspace_measurable lam z) (fun x _=>hpos x)
  · rw [← hm]
    exact setIntegral_le_integral hI (ae_of_all _ hpos)

def smoothGapSet (star z : ℝ) (ls : List ℝ) : Set ℝ :=
  {d | ∃ p q : GhostPlane→ℝ, SmoothTriangleDensity p ∧ SmoothTriangleDensity q ∧
    (∀ lam∈ls, ∀ w : ℝ, (∫ x in ghostHalfspace lam w,p x)=(∫ x in ghostHalfspace lam w,q x)) ∧
    d=|(∫ x in ghostHalfspace star z,p x)-(∫ x in ghostHalfspace star z,q x)|}

theorem smooth_omitted_direction_supremum (star z : ℝ) (hs : 0≤star) (hz : 0<z ∧ z<1)
    (ls : List ℝ) (hls : ∀ lam∈ls, lam≠star) :
    IsLUB (smoothGapSet star z ls) 1 := by
  constructor
  · intro d hd
    obtain ⟨p,q,hp,hq,hcurves,hdiff⟩ := hd
    rw [hdiff]
    have h1 := smooth_density_curve_bounds p hp star z
    have h2 := smooth_density_curve_bounds q hq star z
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  · intro b hb
    by_contra hn
    push Not at hn
    have he : 0<1-b := by linarith
    obtain ⟨p,q,hp,hq,hcurves,hgap⟩ := smooth_omitted_direction_gap star z (1-b) hs hz he ls hls
    let d := |(∫ x in ghostHalfspace star z,p x)-(∫ x in ghostHalfspace star z,q x)|
    have hd : d∈smoothGapSet star z ls := ⟨p,q,hp,hq,hcurves,rfl⟩
    have hd' := hb hd
    have habs : (∫ x in ghostHalfspace star z,p x)-(∫ x in ghostHalfspace star z,q x)≤d := le_abs_self _
    linarith

end
end ViramelisIV
#print axioms ViramelisIV.smooth_density_curve_bounds
#print axioms ViramelisIV.smooth_omitted_direction_supremum
