module
public import GhostBump

@[expose] public section


open Set MeasureTheory Filter
open scoped ENNReal
namespace ViramelisIV
noncomputable section

def ghostSeedProfile (φ : GhostPlane→ℝ) (lam w offset δ t : ℝ) : ℝ :=
  ∫ y, if offset+δ*t+ghostProjection lam y<w then φ y else 0

theorem ghost_profile_identity (φ : GhostPlane→ℝ) (star z v0 δ lam w : ℝ) (x : GhostPlane) :
    ghostSeedResponse φ (ghostPhysicalCenter star z v0 δ x) lam w =
    ghostSeedProfile φ lam w (z+(lam-star)*v0) δ (ghostProjection (lam-star) x) := by
  unfold ghostSeedResponse ghostSeedProfile
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change (if ghostProjection lam (y+ghostPhysicalCenter star z v0 δ x)<w then φ y else 0)=
    (if z+(lam-star)*v0+δ*ghostProjection (lam-star) x+ghostProjection lam y<w then φ y else 0)
  rw [add_comm y (ghostPhysicalCenter star z v0 δ x),ghost_physical_projection]

theorem ghost_target_profile_properties (φ : GhostPlane→ℝ) (star z v0 δ ρ : ℝ)
    (hs : 0≤star) (hδ : 0<δ) (hρ : (1+star)*ρ=δ/4)
    (hφ : Integrable φ) (hpos : ∀ x,0≤φ x) (h1 : ∫ x,φ x=1)
    (hout : ∀ y, y∉Metric.closedBall 0 ρ → φ y=0) :
    let g := ghostSeedProfile φ star z z δ
    (∀ x,0≤g x ∧ g x≤1) ∧ g (-1/2)=1 ∧ g (1/2)=0 := by
  dsimp
  constructor
  · intro t
    have hh := ghostSeedResponse_bound φ hφ hpos h1 (ghostPhysicalCenter star z v0 δ (t,0)) star z
    rw [ghost_profile_identity] at hh
    simpa [ghostProjection] using hh
  constructor
  · unfold ghostSeedProfile
    calc
      _ = ∫ y, φ y := by
        apply integral_congr_ae
        apply ae_of_all
        intro y
        change (if z+δ*(-1/2)+ghostProjection star y<z then φ y else 0)=φ y
        by_cases h : y∈Metric.closedBall 0 ρ
        · have h' := (ghost_seed_margin star δ ρ hs hδ hρ y ((ghost_plane_ball_coords ρ y).mp h)).1
          have hh : z+δ*(-1/2)+ghostProjection star y<z := by linarith
          rw [ite_eq_left hh]
        · rw [hout y h]
          split <;> rfl
      _ = 1 := h1
  · unfold ghostSeedProfile
    calc
      _ = ∫ _ : GhostPlane, (0:ℝ) := by
        apply integral_congr_ae
        apply ae_of_all
        intro y
        change (if z+δ*(1/2)+ghostProjection star y<z then φ y else 0)=0
        by_cases h : y∈Metric.closedBall 0 ρ
        · have h' := (ghost_seed_margin star δ ρ hs hδ hρ y ((ghost_plane_ball_coords ρ y).mp h)).2
          have hh : ¬ z+δ*(1/2)+ghostProjection star y<z := by
            intro h
            exact h' (by linarith)
          rw [ite_eq_right hh]
        · rw [hout y h]
          split <;> rfl
      _ = 0 := by simp

def ghostTriangle : Set GhostPlane := {x | 0<x.2 ∧ x.2<x.1 ∧ x.1<1}

def SmoothTriangleDensity (f : GhostPlane→ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ x,0≤f x) ∧ Integrable f ∧ (∫ x,f x)=1 ∧
  ∃ K : Set GhostPlane, IsCompact K ∧ K⊆ghostTriangle ∧ ∀ x∉K,f x=0

theorem ghost_density_triangle (l : List (ℝ×GhostPlane)) (φ : GhostPlane→ℝ)
    (star z v0 B δ ρ : ℝ) (hs : 0≤star) (hB : 0<B) (hδ : 0<δ) (hρδ : ρ≤δ)
    (h1 : 3*δ*(B*(1+star)+1)<v0)
    (h2 : 3*δ*(B*(1+star)+1)<z-star*v0-v0)
    (h3 : 3*δ*(B*(1+star)+1)<1-(z-star*v0))
    (hbound : ∀ e∈l, |e.2.1|≤B ∧ |e.2.2|≤B)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hI : Integrable φ) (hpos : ∀ x,0≤φ x) (hm : ∫ x,φ x=1)
    (hout : ∀ y, y∉Metric.closedBall 0 ρ → φ y=0)
    (hl : ∀ e∈l,0≤e.1) (hlm : (l.map Prod.fst).sum=1) :
    SmoothTriangleDensity (ghostDensity l φ (ghostPhysicalCenter star z v0 δ)) := by
  refine ⟨ghostDensity_contDiff_infty _ _ _ hφ,ghostDensity_nonnegative _ _ _ hpos hl,
    ghostDensity_integrable _ _ _ hI,(ghostDensity_integral _ _ _ hI hm).trans hlm,?_⟩
  obtain ⟨K,hK,hzero,hmem⟩ := ghostDensity_compact_support l φ (ghostPhysicalCenter star z v0 δ) ρ hout
  refine ⟨K,hK,?_,hzero⟩
  intro x hx
  obtain ⟨e,he,hn⟩ := hmem x hx
  have hh := (ghost_plane_ball_coords ρ (x-ghostPhysicalCenter star z v0 δ e.2)).mp hn
  have ht := ghost_physical_triangle star z v0 B δ hs hB hδ h1 h2 h3 e.2
    (x-ghostPhysicalCenter star z v0 δ e.2) (hbound e he)
    ⟨le_trans hh.1 hρδ,le_trans hh.2 hρδ⟩
  have heq : ghostPhysicalCenter star z v0 δ e.2+(x-ghostPhysicalCenter star z v0 δ e.2)=x := by abel
  rw [heq] at ht
  exact ht

theorem smooth_omitted_direction_gap (star z ε : ℝ) (hs : 0≤star)
    (hz : 0<z ∧ z<1) (he : 0<ε) (ls : List ℝ)
    (hls : ∀ lam∈ls, lam≠star) :
    ∃ p q : GhostPlane→ℝ, SmoothTriangleDensity p ∧ SmoothTriangleDensity q ∧
      (∀ lam∈ls, ∀ w : ℝ, (∫ x in ghostHalfspace lam w,p x)=(∫ x in ghostHalfspace lam w,q x)) ∧
      1-ε < (∫ x in ghostHalfspace star z,p x)-(∫ x in ghostHalfspace star z,q x) := by
  let bs := ls.map (fun lam=>lam-star)
  have hb : ∀ b∈bs, b≠0 := by
    intro b hb'
    obtain ⟨lam,hl,rfl⟩ := List.mem_map.mp hb'
    exact sub_ne_zero.mpr (hls lam hl)
  obtain ⟨L,M,hL,hM,hm1,hm2,hproj,hgap⟩ := finite_omitted_direction_arbitrary_gap bs hb ε he
  obtain ⟨l,hl,hLe⟩ := hL
  obtain ⟨m,hm,hMe⟩ := hM
  have hlm : (l.map Prod.fst).sum=1 := by
    have hh := hLe ghostOne
    rw [hm1] at hh
    simpa [ghostOne] using hh.symm
  have hmm : (m.map Prod.fst).sum=1 := by
    have hh := hMe ghostOne
    rw [hm2] at hh
    simpa [ghostOne] using hh.symm
  obtain ⟨B,hB,hbound⟩ := finite_atoms_bound (l++m)
  obtain ⟨v0,hv0⟩ := ghost_center_exists star z hs hz
  obtain ⟨δ,ρ,hδ,hρ,hρδ,hρprod,hδ1,hδ2,hδ3⟩ := ghost_scale_exists star z v0 B hs hB hv0
  let φ := ghostBump2 ρ hρ
  let ctr := ghostPhysicalCenter star z v0 δ
  have hφ := ghostBump2_contDiff ρ hρ
  have hI := ghostBump2_integrable ρ hρ
  have hpos := ghostBump2_nonnegative ρ hρ
  have hφm := ghostBump2_integral ρ hρ
  have hout := ghostBump2_zero_outside ρ hρ
  let p := ghostDensity l φ ctr
  let q := ghostDensity m φ ctr
  have hp : SmoothTriangleDensity p :=
    ghost_density_triangle l φ star z v0 B δ ρ hs hB hδ hρδ hδ1 hδ2 hδ3
      (fun e he=>hbound e (List.mem_append.mpr (Or.inl he))) hφ hI hpos hφm hout hl hlm
  have hq : SmoothTriangleDensity q :=
    ghost_density_triangle m φ star z v0 B δ ρ hs hB hδ hρδ hδ1 hδ2 hδ3
      (fun e he=>hbound e (List.mem_append.mpr (Or.inr he))) hφ hI hpos hφm hout hm hmm
  have hpcurve : ∀ lam w, (∫ x in ghostHalfspace lam w,p x)=
      L (fun x=>ghostSeedProfile φ lam w (z+(lam-star)*v0) δ (ghostProjection (lam-star) x)) := by
    intro lam w
    change ghostSmoothCurve l φ ctr lam w=_
    rw [ghostSmoothCurve_sum l φ ctr hI,hLe]
    congr 1
    apply List.map_congr_left
    intro e he
    unfold ctr
    rw [ghost_profile_identity]
  have hqcurve : ∀ lam w, (∫ x in ghostHalfspace lam w,q x)=
      M (fun x=>ghostSeedProfile φ lam w (z+(lam-star)*v0) δ (ghostProjection (lam-star) x)) := by
    intro lam w
    change ghostSmoothCurve m φ ctr lam w=_
    rw [ghostSmoothCurve_sum m φ ctr hI,hMe]
    congr 1
    apply List.map_congr_left
    intro e he
    unfold ctr
    rw [ghost_profile_identity]
  refine ⟨p,q,hp,hq,?_,?_⟩
  · intro lam hlam w
    rw [hpcurve,hqcurve]
    exact hproj (lam-star) (List.mem_map.mpr ⟨lam,hlam,rfl⟩) _
  · rw [hpcurve,hqcurve]
    simp only [sub_self,zero_mul,add_zero,ghostProjection] 
    have H := ghost_target_profile_properties φ star z v0 δ ρ hs hδ hρprod hI hpos hφm hout
    dsimp at H
    simpa [ghostProjection] using hgap (ghostSeedProfile φ star z z δ) H.1 H.2.1 H.2.2

end
end ViramelisIV
#print axioms ViramelisIV.ghost_profile_identity
#print axioms ViramelisIV.ghost_target_profile_properties
#print axioms ViramelisIV.ghost_density_triangle
#print axioms ViramelisIV.smooth_omitted_direction_gap
