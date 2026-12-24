module
public import CriticalCostFactorPrep
public import CriticalCostIntegralContinuous

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

def costSlopeField (b : ℝ) (z : ℝ×(ℝ×(ℝ×ℝ))) : ℝ := shootingSlope b z.2.1 z.2.2.2
def costIkField (b H η : ℝ) (z : ℝ×(ℝ×(ℝ×ℝ))) : ℝ :=
  shootingH b z.2.2.2*shootingG b H z.1 η z.2.2.2
def costIcField (b η : ℝ) (z : ℝ×(ℝ×(ℝ×ℝ))) : ℝ :=
  (shootingF b z.2.1 z.2.2.2-z.2.2.1)/(η*M z.2.2.2*(b-z.2.2.2))

theorem cost_fields_continuous (b H η : ℝ) (z : ℝ×(ℝ×(ℝ×ℝ)))
    (hb : b<1) (hη : 0<η) (hm : 0<z.2.2.2 ∧ z.2.2.2<b) :
    ContinuousAt (costSlopeField b) z ∧ ContinuousAt (costIkField b H η) z ∧ ContinuousAt (costIcField b η) z := by
  have hden : η*M z.2.2.2*(b-z.2.2.2)≠0 := by
    unfold M
    exact (mul_pos (mul_pos hη (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb)))) (sub_pos.mpr hm.2)).ne'
  have hdenC : ContinuousAt (fun z : ℝ×(ℝ×(ℝ×ℝ))=>η*M z.2.2.2*(b-z.2.2.2)) z := by unfold M; fun_prop
  have hMb : b-z.2.2.2≠0 := sub_ne_zero.mpr hm.2.ne'
  constructor
  · unfold costSlopeField shootingSlope
    exact (by fun_prop : ContinuousAt (fun z : ℝ×(ℝ×(ℝ×ℝ))=>(1/(2*b)-z.2.1)*b) z).div
      (by fun_prop : ContinuousAt (fun z : ℝ×(ℝ×(ℝ×ℝ))=>(b-z.2.2.2)^2) z) (pow_ne_zero _ hMb)
  constructor
  · unfold costIkField shootingH shootingG
    have hh := (by fun_prop : ContinuousAt (fun z : ℝ×(ℝ×(ℝ×ℝ))=>z.2.2.2) z).div
      (by fun_prop : ContinuousAt (fun z : ℝ×(ℝ×(ℝ×ℝ))=>b-z.2.2.2) z) hMb
    have hg : ContinuousAt (fun z : ℝ×(ℝ×(ℝ×ℝ))=>activeF b H z.1 z.2.2.2) z := by unfold activeF; fun_prop
    exact hh.mul (hg.div hdenC hden)
  · unfold costIcField
    have hh : ContinuousAt (fun z : ℝ×(ℝ×(ℝ×ℝ))=>shootingF b z.2.1 z.2.2.2) z := by
      unfold shootingF shootingH
      have hh := (by fun_prop : ContinuousAt (fun z : ℝ×(ℝ×(ℝ×ℝ))=>z.2.2.2) z).div
        (by fun_prop : ContinuousAt (fun z : ℝ×(ℝ×(ℝ×ℝ))=>b-z.2.2.2) z) hMb
      exact continuousAt_const.add ((continuousAt_const.sub (by fun_prop : ContinuousAt (fun z : ℝ×(ℝ×(ℝ×ℝ))=>z.2.1) z)).mul hh)
    exact (hh.sub (by fun_prop)).div hdenC hden

theorem cost_fields_compact_bound (a N b H η c k : ℝ)
    (ha : 0<a) (_han : a≤N) (hNb : N<b) (hb : b<1) (hη : 0<η) :
    ∃ C≥0,∀ z∈(Icc (c-1) (c+1) ×ˢ (Icc (k-1) (k+1) ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc a N))),
      |costSlopeField b z|≤C ∧ |costIkField b H η z|≤C ∧ |costIcField b η z|≤C := by
  let S:= Icc (c-1) (c+1) ×ˢ (Icc (k-1) (k+1) ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc a N))
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hc : ∀ z∈S, ContinuousAt (costSlopeField b) z ∧ ContinuousAt (costIkField b H η) z ∧ ContinuousAt (costIcField b η) z := by
    intro z hz
    exact cost_fields_continuous b H η z hb hη ⟨lt_of_lt_of_le ha hz.2.2.2.1,lt_of_le_of_lt hz.2.2.2.2 hNb⟩
  let f:=fun z=>|costSlopeField b z|+|costIkField b H η z|+|costIcField b η z|
  have hfc : ContinuousOn f S := fun z hz=>((hc z hz).1.abs.add (hc z hz).2.1.abs |>.add (hc z hz).2.2.abs).continuousWithinAt
  obtain ⟨C,hC⟩ := (hs.image_of_continuousOn hfc).bddAbove
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hz
  have hh : f z≤max C 0 := le_trans (hC ⟨z,hz,rfl⟩) (le_max_left _ _)
  unfold f at hh
  exact ⟨by linarith [abs_nonneg (costIkField b H η z),abs_nonneg (costIcField b η z)],
    by linarith [abs_nonneg (costSlopeField b z),abs_nonneg (costIcField b η z)],
    by linarith [abs_nonneg (costSlopeField b z),abs_nonneg (costIkField b H η z)]⟩

end
end ViramelisIV
#print axioms ViramelisIV.cost_fields_continuous
#print axioms ViramelisIV.cost_fields_compact_bound