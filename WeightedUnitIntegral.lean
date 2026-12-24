module
public import ContinuousMapRationalSmooth
public import ACNoWallSmooth
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

abbrev SmoothUnitInterval := Set.Icc (0:ℝ) 1

def smoothUnitScale (t : ℝ) (u : SmoothUnitInterval) : SmoothUnitInterval :=
  ⟨clampReal 0 1 t*(u:ℝ),by
    obtain ⟨ht0,ht1⟩:=clampReal_mem 0 1 t (by norm_num)
    exact ⟨mul_nonneg ht0 u.2.1,by nlinarith [mul_le_mul_of_nonneg_right ht1 u.2.1,u.2.2]⟩⟩

theorem smooth_unit_scale_continuous : Continuous (fun z:SmoothUnitInterval×ℝ=>smoothUnitScale z.2 z.1) := by
  apply Continuous.subtype_mk
  exact ((clampReal_lipschitz 0 1).continuous.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)

def weightedUnitIntegral (n : ℕ) (f : C(SmoothUnitInterval,ℝ)) : C(SmoothUnitInterval,ℝ) where
  toFun u:=∫ t in (0:ℝ)..1,t^n*f (smoothUnitScale t u)
  continuous_toFun := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun u t=>t^n*f (smoothUnitScale t u))
    exact (continuous_snd.pow n).mul (f.continuous.comp smooth_unit_scale_continuous)

theorem weighted_integrand_continuous (n : ℕ) (f : C(SmoothUnitInterval,ℝ)) (u : SmoothUnitInterval) :
    Continuous (fun t:ℝ=>t^n*f (smoothUnitScale t u)) := by
  have hh : Continuous (fun t:ℝ=>smoothUnitScale t u) :=
    smooth_unit_scale_continuous.comp (continuous_const.prodMk continuous_id)
  exact (continuous_id.pow n).mul (f.continuous.comp hh)

theorem weighted_unit_integral_norm (n : ℕ) (f : C(SmoothUnitInterval,ℝ)) :
    ‖weightedUnitIntegral n f‖≤(1/((n:ℝ)+1))*‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro u
  change ‖∫ t in (0:ℝ)..1,t^n*f (smoothUnitScale t u)‖≤_
  have hI : IntervalIntegrable (fun t:ℝ=>t^n*f (smoothUnitScale t u)) volume 0 1 := (weighted_integrand_continuous n f u).intervalIntegrable 0 1
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (f:=fun t:ℝ=>t^n*f (smoothUnitScale t u)) (μ:=volume) (show (0:ℝ)≤1 by norm_num)
  have hc : Continuous (fun t:ℝ=>t^n*‖f‖) := by fun_prop
  have hcmp := intervalIntegral.integral_mono_on (show (0:ℝ)≤1 by norm_num) hI.norm (hc.intervalIntegrable 0 1) (fun t ht=>by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.1 _)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (smoothUnitScale t u)) (pow_nonneg ht.1 n))
  have he : (∫ t in (0:ℝ)..1,t^n*‖f‖)=(1/((n:ℝ)+1))*‖f‖ := by
    rw [intervalIntegral.integral_mul_const,integral_pow]
    simp
  exact le_trans hnorm (he ▸ hcmp)

def weightedUnitIntegralLinear (n : ℕ) : C(SmoothUnitInterval,ℝ) →ₗ[ℝ] C(SmoothUnitInterval,ℝ) where
  toFun := weightedUnitIntegral n
  map_add' f g := by
    ext u
    change (∫ t in (0:ℝ)..1,t^n*(f (smoothUnitScale t u)+g (smoothUnitScale t u))) =
      (∫ t in (0:ℝ)..1,t^n*f (smoothUnitScale t u))+(∫ t in (0:ℝ)..1,t^n*g (smoothUnitScale t u))
    simp_rw [mul_add]
    exact intervalIntegral.integral_add ((weighted_integrand_continuous n f u).intervalIntegrable 0 1)
      ((weighted_integrand_continuous n g u).intervalIntegrable 0 1)
  map_smul' c f := by
    ext u
    change (∫ t in (0:ℝ)..1,t^n*(c*f (smoothUnitScale t u)))=c*(∫ t in (0:ℝ)..1,t^n*f (smoothUnitScale t u))
    simp_rw [show ∀ t:ℝ,t^n*(c*f (smoothUnitScale t u))=c*(t^n*f (smoothUnitScale t u)) by intro t; ring]
    exact intervalIntegral.integral_const_mul c _

def weightedUnitIntegralCLM (n : ℕ) : C(SmoothUnitInterval,ℝ) →L[ℝ] C(SmoothUnitInterval,ℝ) :=
  (weightedUnitIntegralLinear n).mkContinuous (1/((n:ℝ)+1)) (weighted_unit_integral_norm n)

theorem weighted_unit_integral_clm_norm (n : ℕ) : ‖weightedUnitIntegralCLM n‖≤1/((n:ℝ)+1) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact weighted_unit_integral_norm n

end
end ViramelisIV
#print axioms ViramelisIV.smooth_unit_scale_continuous
#print axioms ViramelisIV.weighted_integrand_continuous
#print axioms ViramelisIV.weighted_unit_integral_norm
#print axioms ViramelisIV.weighted_unit_integral_clm_norm
