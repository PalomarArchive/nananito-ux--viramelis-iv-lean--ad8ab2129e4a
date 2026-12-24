module
public import GhostDensity
public import GhostGeometry
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section


open Set MeasureTheory
namespace ViramelisIV
noncomputable section

def ghostBump1 (ρ : ℝ) (hp : 0<ρ) : ContDiffBump (0:ℝ) :=
  ⟨ρ/2,ρ,by positivity,by linarith⟩

def ghostBump2 (ρ : ℝ) (hp : 0<ρ) (x : GhostPlane) : ℝ :=
  (ghostBump1 ρ hp).normed volume x.1*(ghostBump1 ρ hp).normed volume x.2

theorem ghostBump2_contDiff (ρ : ℝ) (hp : 0<ρ) : ContDiff ℝ (⊤ : ℕ∞) (ghostBump2 ρ hp) := by
  unfold ghostBump2
  have h : ContDiff ℝ (⊤ : ℕ∞) ((ghostBump1 ρ hp).normed volume) := (ghostBump1 ρ hp).contDiff_normed
  exact (h.comp contDiff_fst).mul (h.comp contDiff_snd)

theorem ghostBump2_nonnegative (ρ : ℝ) (hp : 0<ρ) (x : GhostPlane) :
    0≤ghostBump2 ρ hp x :=
  mul_nonneg ((ghostBump1 ρ hp).nonneg_normed x.1) ((ghostBump1 ρ hp).nonneg_normed x.2)

theorem ghost_plane_ball_coords (ρ : ℝ) (x : GhostPlane) :
    x∈Metric.closedBall 0 ρ ↔ |x.1|≤ρ ∧ |x.2|≤ρ := by
  rw [Metric.mem_closedBall,dist_eq_norm,sub_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]

theorem ghostBump2_zero_outside (ρ : ℝ) (hp : 0<ρ) (x : GhostPlane)
    (hx : x∉Metric.closedBall 0 ρ) : ghostBump2 ρ hp x=0 := by
  rw [ghost_plane_ball_coords] at hx
  unfold ghostBump2
  by_cases h : |x.1|≤ρ
  · have hh : ¬ |x.2|≤ρ := fun hh=>hx ⟨h,hh⟩
    have hz : (ghostBump1 ρ hp).normed volume x.2=0 := by
      by_contra hn
      have hm : x.2 ∈ Function.support ((ghostBump1 ρ hp).normed volume) := hn
      rw [(ghostBump1 ρ hp).support_normed_eq] at hm
      have hm' : |x.2|<ρ := by simpa [Metric.mem_ball,Real.dist_eq,ghostBump1] using hm
      exact hh hm'.le
    rw [hz,mul_zero]
  · have hz : (ghostBump1 ρ hp).normed volume x.1=0 := by
      by_contra hn
      have hm : x.1 ∈ Function.support ((ghostBump1 ρ hp).normed volume) := hn
      rw [(ghostBump1 ρ hp).support_normed_eq] at hm
      have hm' : |x.1|<ρ := by simpa [Metric.mem_ball,Real.dist_eq,ghostBump1] using hm
      exact h hm'.le
    rw [hz,zero_mul]

theorem ghostBump2_compact (ρ : ℝ) (hp : 0<ρ) : HasCompactSupport (ghostBump2 ρ hp) := by
  unfold HasCompactSupport
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:GhostPlane) ρ) (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hn
  exact hx (ghostBump2_zero_outside ρ hp x hn)

theorem ghostBump2_integrable (ρ : ℝ) (hp : 0<ρ) : Integrable (ghostBump2 ρ hp) :=
  (ghostBump2_contDiff ρ hp).continuous.integrable_of_hasCompactSupport (ghostBump2_compact ρ hp)

theorem ghostBump2_integral (ρ : ℝ) (hp : 0<ρ) : ∫ x,ghostBump2 ρ hp x=1 := by
  unfold ghostBump2
  change (∫ x, (ghostBump1 ρ hp).normed volume x.1*(ghostBump1 ρ hp).normed volume x.2
    ∂((volume : Measure ℝ).prod (volume : Measure ℝ)))=1
  rw [integral_prod_mul,(ghostBump1 ρ hp).integral_normed,one_mul]

theorem ghostDensity_contDiff_infty (l : List (ℝ×GhostPlane)) (φ : GhostPlane→ℝ) (ctr : GhostPlane→GhostPlane)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ (⊤ : ℕ∞) (ghostDensity l φ ctr) := by
  induction l with
  | nil => exact contDiff_const
  | cons a l ih =>
    change ContDiff ℝ (⊤ : ℕ∞) (fun x=>a.1*φ (x-ctr a.2)+ghostDensity l φ ctr x)
    exact (contDiff_const.mul (hφ.comp (contDiff_id.sub contDiff_const))).add ih

end
end ViramelisIV
#print axioms ViramelisIV.ghostBump2_contDiff
#print axioms ViramelisIV.ghostBump2_nonnegative
#print axioms ViramelisIV.ghost_plane_ball_coords
#print axioms ViramelisIV.ghostBump2_zero_outside
#print axioms ViramelisIV.ghostBump2_compact
#print axioms ViramelisIV.ghostBump2_integrable
#print axioms ViramelisIV.ghostBump2_integral

#print axioms ViramelisIV.ghostDensity_contDiff_infty
