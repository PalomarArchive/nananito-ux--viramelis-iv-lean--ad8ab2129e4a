module
public import GhostArbitraryGap
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section


open Set MeasureTheory
namespace ViramelisIV
noncomputable section

local instance ghostPlaneVolumeInvariant : (volume : Measure GhostPlane).IsAddRightInvariant := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant
  infer_instance

def ghostHalfspace (lam z : ℝ) : Set GhostPlane :=
  {x | ghostProjection lam x<z}

def ghostDensity (l : List (ℝ×GhostPlane)) (φ : GhostPlane→ℝ) (ctr : GhostPlane→GhostPlane) :
    GhostPlane → ℝ
  | x => (l.map (fun e=>e.1*φ (x-ctr e.2))).sum

def ghostSeedResponse (φ : GhostPlane→ℝ) (c : GhostPlane) (lam z : ℝ) : ℝ :=
  ∫ y, (if ghostProjection lam (y+c)<z then φ y else 0)

def ghostSmoothCurve (l : List (ℝ×GhostPlane)) (φ : GhostPlane→ℝ) (ctr : GhostPlane→GhostPlane)
    (lam z : ℝ) : ℝ :=
  ∫ x in ghostHalfspace lam z, ghostDensity l φ ctr x

theorem ghostHalfspace_measurable (lam z : ℝ) : MeasurableSet (ghostHalfspace lam z) := by
  unfold ghostHalfspace ghostProjection
  apply measurableSet_lt (by fun_prop) measurable_const

theorem ghostDensity_contDiff (l : List (ℝ×GhostPlane)) (φ : GhostPlane→ℝ) (ctr : GhostPlane→GhostPlane)
    (hφ : ContDiff ℝ ⊤ φ) : ContDiff ℝ ⊤ (ghostDensity l φ ctr) := by
  induction l with
  | nil => exact contDiff_const
  | cons a l ih =>
    change ContDiff ℝ ⊤ (fun x=>a.1*φ (x-ctr a.2)+ghostDensity l φ ctr x)
    exact (contDiff_const.mul (hφ.comp (contDiff_id.sub contDiff_const))).add ih

theorem ghostDensity_nonnegative (l : List (ℝ×GhostPlane)) (φ : GhostPlane→ℝ) (ctr : GhostPlane→GhostPlane)
    (hφ : ∀ x, 0≤φ x) (hl : ∀ e∈l,0≤e.1) (x : GhostPlane) :
    0≤ghostDensity l φ ctr x := by
  unfold ghostDensity
  apply List.sum_nonneg
  intro t ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  exact mul_nonneg (hl e he) (hφ _)

theorem ghostDensity_integrable (l : List (ℝ×GhostPlane)) (φ : GhostPlane→ℝ) (ctr : GhostPlane→GhostPlane)
    (hφ : Integrable φ) : Integrable (ghostDensity l φ ctr) := by
  induction l with
  | nil => exact integrable_zero _ _ _
  | cons a l ih =>
    change Integrable (fun x=>a.1*φ (x-ctr a.2)+ghostDensity l φ ctr x)
    have ht : Integrable (fun x=>φ (x-ctr a.2)) := by
      simpa only [sub_eq_add_neg] using hφ.comp_add_right (-ctr a.2)
    exact (ht.const_mul a.1).add ih

theorem ghostDensity_integral (l : List (ℝ×GhostPlane)) (φ : GhostPlane→ℝ) (ctr : GhostPlane→GhostPlane)
    (hφ : Integrable φ) (h1 : ∫ x,φ x=1) :
    (∫ x,ghostDensity l φ ctr x)=(l.map Prod.fst).sum := by
  induction l with
  | nil => simp [ghostDensity]
  | cons a l ih =>
    change (∫ x,a.1*φ (x-ctr a.2)+ghostDensity l φ ctr x)=a.1+(l.map Prod.fst).sum
    have ht : Integrable (fun x=>φ (x-ctr a.2)) := by
      simpa only [sub_eq_add_neg] using hφ.comp_add_right (-ctr a.2)
    rw [integral_add (ht.const_mul a.1) (ghostDensity_integrable l φ ctr hφ),integral_const_mul,ih]
    simp_rw [sub_eq_add_neg]
    rw [integral_add_right_eq_self φ (-ctr a.2),h1,mul_one]

theorem ghostSeedResponse_bound (φ : GhostPlane→ℝ) (hφ : Integrable φ) (hpos : ∀ x,0≤φ x)
    (h1 : ∫ x,φ x=1) (c : GhostPlane) (lam z : ℝ) :
    0≤ghostSeedResponse φ c lam z ∧ ghostSeedResponse φ c lam z≤1 := by
  have hs : MeasurableSet {y : GhostPlane | ghostProjection lam (y+c)<z} := by
    unfold ghostProjection
    apply measurableSet_lt (by fun_prop) measurable_const
  have hI : Integrable (fun y=>if ghostProjection lam (y+c)<z then φ y else 0) := by
    have hi := hφ.indicator hs
    convert hi using 1
    funext y
    by_cases h : ghostProjection lam (y+c)<z
    · have h' : y∈{y : GhostPlane | ghostProjection lam (y+c)<z} := h
      rw [ite_eq_left h,indicator_of_mem h']
    · have h' : y∉{y : GhostPlane | ghostProjection lam (y+c)<z} := h
      rw [ite_eq_right h,indicator_of_notMem h']
  constructor
  · exact integral_nonneg (fun y=>by split <;> simp_all [hpos y])
  · rw [← h1]
    exact integral_mono hI hφ (fun y=>by split <;> simp_all [hpos y])

theorem ghostSeedResponse_translate (φ : GhostPlane→ℝ) (c : GhostPlane) (lam z : ℝ) :
    (∫ x in ghostHalfspace lam z, φ (x-c))=ghostSeedResponse φ c lam z := by
  rw [← integral_indicator (ghostHalfspace_measurable lam z)]
  unfold ghostSeedResponse
  let f := fun x : GhostPlane => (ghostHalfspace lam z).indicator (fun x=>φ (x-c)) x
  change (∫ x,f x)=_
  rw [← integral_add_right_eq_self f c]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  unfold f
  change (ghostHalfspace lam z).indicator (fun x=>φ (x-c)) (y+c) = (if ghostProjection lam (y+c)<z then φ y else 0)
  by_cases h : ghostProjection lam (y+c)<z
  · have hh : y+c∈ghostHalfspace lam z := h
    rw [indicator_of_mem hh,ite_eq_left h,add_sub_cancel_right]
  · have hh : y+c∉ghostHalfspace lam z := h
    rw [indicator_of_notMem hh,ite_eq_right h]

theorem ghostSmoothCurve_sum (l : List (ℝ×GhostPlane)) (φ : GhostPlane→ℝ)
    (ctr : GhostPlane→GhostPlane) (hφ : Integrable φ) (lam z : ℝ) :
    ghostSmoothCurve l φ ctr lam z=(l.map (fun e=>e.1*ghostSeedResponse φ (ctr e.2) lam z)).sum := by
  induction l with
  | nil => simp [ghostSmoothCurve,ghostDensity]
  | cons a l ih =>
    unfold ghostSmoothCurve at *
    change (∫ x in ghostHalfspace lam z, a.1*φ (x-ctr a.2)+ghostDensity l φ ctr x)=_
    have ht : Integrable (fun x=>φ (x-ctr a.2)) := by
      simpa only [sub_eq_add_neg] using hφ.comp_add_right (-ctr a.2)
    rw [integral_add ((ht.const_mul a.1).integrableOn) ((ghostDensity_integrable l φ ctr hφ).integrableOn),
      integral_const_mul,ghostSeedResponse_translate,ih]
    rfl

theorem ghostDensity_compact_support (l : List (ℝ×GhostPlane)) (φ : GhostPlane→ℝ)
    (ctr : GhostPlane→GhostPlane) (ρ : ℝ)
    (hout : ∀ y, y∉Metric.closedBall 0 ρ → φ y=0) :
    ∃ K : Set GhostPlane, IsCompact K ∧
      (∀ x∉K, ghostDensity l φ ctr x=0) ∧
      (∀ x∈K, ∃ e∈l, x-ctr e.2∈Metric.closedBall 0 ρ) := by
  induction l with
  | nil =>
    exact ⟨∅,isCompact_empty,by simp [ghostDensity],by simp⟩
  | cons a l ih =>
    obtain ⟨K,hK,hzero,hmem⟩ := ih
    let B := Metric.closedBall (ctr a.2) ρ
    refine ⟨B∪K,(isCompact_closedBall _ _).union hK,?_,?_⟩
    · intro x hx
      have hh := not_or.mp (show ¬(x∈B ∨ x∈K) from hx)
      have h : x-ctr a.2∉Metric.closedBall 0 ρ := by
        intro h
        apply hh.1
        exact (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp h))
      change a.1*φ (x-ctr a.2)+ghostDensity l φ ctr x=0
      rw [hout _ h,hzero x hh.2,mul_zero,add_zero]
    · intro x hx
      rcases hx with hx|hx
      · refine ⟨a,List.mem_cons_self,?_⟩
        exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx)
      · obtain ⟨e,he,h⟩ := hmem x hx
        exact ⟨e,List.mem_cons_of_mem _ he,h⟩

end
end ViramelisIV
#print axioms ViramelisIV.ghostHalfspace_measurable
#print axioms ViramelisIV.ghostDensity_contDiff
#print axioms ViramelisIV.ghostDensity_nonnegative
#print axioms ViramelisIV.ghostDensity_integrable
#print axioms ViramelisIV.ghostDensity_integral
#print axioms ViramelisIV.ghostSeedResponse_bound
#print axioms ViramelisIV.ghostSeedResponse_translate
#print axioms ViramelisIV.ghostSmoothCurve_sum
#print axioms ViramelisIV.ghostDensity_compact_support
