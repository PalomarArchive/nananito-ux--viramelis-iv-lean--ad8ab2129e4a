module
public import ObservableMass
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section


open Set MeasureTheory
open scoped BigOperators
namespace ViramelisIV
noncomputable section

abbrev UnitInterval := Set.Icc (0:ℝ) 1

theorem unit_power_integrable (μ : Measure UnitInterval) [IsFiniteMeasure μ] (k : ℕ) :
    Integrable (fun x : UnitInterval=>(x.val:ℝ)^k) μ := by
  apply bounded_measurable_integrable μ _ 1
  · fun_prop
  · intro x
    rw [abs_of_nonneg (pow_nonneg x.property.1 _)]
    exact pow_le_one₀ x.property.1 x.property.2

theorem unit_polynomial_integral_eq (μ ν : Measure UnitInterval) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ∀ k : ℕ, (∫ x : UnitInterval,x.val^k ∂μ)=(∫ x : UnitInterval,x.val^k ∂ν))
    (p : Polynomial ℝ) :
    (∫ x : UnitInterval,p.eval x.val ∂μ)=(∫ x : UnitInterval,p.eval x.val ∂ν) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun j _ => (unit_power_integrable μ j).const_mul _),
      integral_finsetSum _ (fun j _ => (unit_power_integrable ν j).const_mul _)]
  simp_rw [integral_const_mul,hm]

theorem unit_polynomial_integrable (μ : Measure UnitInterval) [IsFiniteMeasure μ] (p : Polynomial ℝ) :
    Integrable (fun x : UnitInterval=>p.eval x.val) μ := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ (fun j _ => (unit_power_integrable μ j).const_mul _)

theorem integral_uniform_error {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsFiniteMeasure μ]
    (f g : I→ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (ε : ℝ)
    (h : ∀ i, |f i-g i|≤ε) :
    |(∫ i,f i ∂μ)-(∫ i,g i ∂μ)| ≤ (μ Set.univ).toReal*ε := by
  rw [← integral_sub hf hg]
  calc
    _ ≤ ∫ i,|f i-g i| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : I, ε ∂μ := integral_mono (hf.sub hg).abs (integrable_const _) h
    _ = _ := by simp [integral_const,measureReal_def,smul_eq_mul]

theorem unit_moments_determine_measure (μ ν : Measure UnitInterval) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ∀ k : ℕ, (∫ x : UnitInterval,x.val^k ∂μ)=(∫ x : UnitInterval,x.val^k ∂ν)) :
    μ=ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hfμ : Integrable (fun x => f x) μ :=
    bounded_measurable_integrable μ _ ‖f‖ f.continuous.measurable (fun x=>by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  have hfν : Integrable (fun x => f x) ν :=
    bounded_measurable_integrable ν _ ‖f‖ f.continuous.measurable (fun x=>by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  by_contra hn
  let d := |(∫ x,f x ∂μ)-(∫ x,f x ∂ν)|
  have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hn)
  let A := (μ Set.univ).toReal+(ν Set.univ).toReal+1
  have hA : 0<A := by
    unfold A
    positivity
  let ε := d/(2*A)
  have hε : 0<ε := div_pos hd (by positivity)
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f.toContinuousMap ε hε
  have hpt : ∀ x : UnitInterval, |p.eval x.val-f x|≤ε := by
    intro x
    have hh := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn UnitInterval - f.toContinuousMap) x
    have hh' : |p.eval x.val-f x| ≤ ‖p.toContinuousMapOn UnitInterval-f.toContinuousMap‖ := by
      simpa [Real.norm_eq_abs] using hh
    exact le_trans hh' hp.le
  have h1 := integral_uniform_error μ (fun x=>p.eval x.val) (fun x=>f x) (unit_polynomial_integrable μ p) hfμ ε hpt
  have h2 := integral_uniform_error ν (fun x=>p.eval x.val) (fun x=>f x) (unit_polynomial_integrable ν p) hfν ε hpt
  have he := unit_polynomial_integral_eq μ ν hm p
  have hh : d≤(μ Set.univ).toReal*ε+(ν Set.univ).toReal*ε := by
    have h : d≤|(∫ x,p.eval x.val ∂μ)-(∫ x,f x ∂μ)|+
        |(∫ x,p.eval x.val ∂ν)-(∫ x,f x ∂ν)| := by
      unfold d
      rw [show (∫ x,f x ∂μ)-(∫ x,f x ∂ν)=
        -((∫ x,p.eval x.val ∂μ)-(∫ x,f x ∂μ))+((∫ x,p.eval x.val ∂ν)-(∫ x,f x ∂ν)) by linarith]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    linarith
  have hE : ε*(2*A)=d := (div_mul_cancel₀ _ (by positivity : 2*A≠0))
  unfold A at hE
  nlinarith [ENNReal.toReal_nonneg (a:=μ Set.univ),ENNReal.toReal_nonneg (a:=ν Set.univ),mul_pos hε hA]

end
end ViramelisIV
#print axioms ViramelisIV.unit_power_integrable
#print axioms ViramelisIV.unit_polynomial_integral_eq
#print axioms ViramelisIV.unit_polynomial_integrable
#print axioms ViramelisIV.integral_uniform_error
#print axioms ViramelisIV.unit_moments_determine_measure
