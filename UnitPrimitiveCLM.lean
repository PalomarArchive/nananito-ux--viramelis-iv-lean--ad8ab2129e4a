module
public import SaddleTimeFixedMap

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem saddle_unit_coord_norm : ‖saddleUnitCoord‖≤1 := by
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro t
  change ‖(t:ℝ)‖≤1
  rw [Real.norm_eq_abs,abs_of_nonneg t.2.1]
  exact t.2.2

def unitCoordinateMulLinear : C(SmoothUnitInterval,ℝ)→ₗ[ℝ] C(SmoothUnitInterval,ℝ) where
  toFun f:=saddleUnitCoord*f
  map_add' f g:=mul_add _ _ _
  map_smul' c f:=by ext t; change (t:ℝ)*(c*f t)=c*((t:ℝ)*f t); ring

def unitCoordinateMulCLM : C(SmoothUnitInterval,ℝ)→L[ℝ] C(SmoothUnitInterval,ℝ) :=
  unitCoordinateMulLinear.mkContinuous 1 (by
    intro f
    change ‖saddleUnitCoord*f‖≤1*‖f‖
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right saddle_unit_coord_norm (norm_nonneg _)))

def unitPrimitiveCLM : C(SmoothUnitInterval,ℝ)→L[ℝ] C(SmoothUnitInterval,ℝ) :=
  unitCoordinateMulCLM.comp (weightedUnitIntegralCLM 0)

theorem unit_primitive_norm : ‖unitPrimitiveCLM‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  change ‖saddleUnitCoord*(weightedUnitIntegral 0 f)‖≤1*‖f‖
  calc
    _≤‖saddleUnitCoord‖*‖weightedUnitIntegral 0 f‖ := norm_mul_le _ _
    _≤1*‖f‖ := by
      have hh:=weighted_unit_integral_norm 0 f
      norm_num at hh
      exact mul_le_mul saddle_unit_coord_norm hh (norm_nonneg _) (by norm_num)

theorem unit_primitive_eval (f : C(SmoothUnitInterval,ℝ)) (v:SmoothUnitInterval) :
    unitPrimitiveCLM f v=(v:ℝ)*(∫ t in (0:ℝ)..1,f (smoothUnitScale t v)) := by
  change (v:ℝ)*(∫ t in (0:ℝ)..1,t^0*f (smoothUnitScale t v))=_
  simp only [pow_zero,one_mul]

end
end ViramelisIV
#print axioms ViramelisIV.saddle_unit_coord_norm
#print axioms ViramelisIV.unit_primitive_norm
#print axioms ViramelisIV.unit_primitive_eval
