module
public import UniformPrice
public import ProjectionMoments

@[expose] public section


open Set MeasureTheory
namespace ViramelisIV
noncomputable section

def measureOptionValue {I : Type*} [MeasurableSpace I] (μ : Measure I) (b h : I → ℝ) (m : ℝ) : ℝ :=
  ∫ i, optionValue (b i) (h i) m ∂μ

theorem measure_option_interp {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (b h : I → ℝ) (d e m : ℝ) (hd : d≤m) (he : m≤e) (hde : d<e)
    (hi : ∀ t, Integrable (fun i => optionValue (b i) (h i) t) μ) :
    measureOptionValue μ b h m ≤ (e-m)/(e-d)*measureOptionValue μ b h d+
      (m-d)/(e-d)*measureOptionValue μ b h e+(m-d)*(e-m)/2 := by
  let D := fun i : I => (e-m)/(e-d)*optionValue (b i) (h i) d
  let E := fun i : I => (m-d)/(e-d)*optionValue (b i) (h i) e
  let K := (m-d)*(e-m)/2
  have hD : Integrable D μ := (hi d).const_mul _
  have hE : Integrable E μ := (hi e).const_mul _
  have hK : Integrable (fun _ : I => K) μ := integrable_const _
  unfold measureOptionValue
  calc
    _ ≤ ∫ i, D i+E i+K ∂μ := integral_mono (hi m) ((hD.add hE).add hK)
      (fun i => option_interpolation _ _ _ _ _ hd he hde)
    _ = _ := by
      change (∫ i, (D+E) i+K ∂μ) = _
      rw [integral_add (hD.add hE) hK]
      simp only [Pi.add_apply]
      rw [integral_add hD hE]
      unfold D E K
      rw [integral_const_mul,integral_const_mul,integral_const]
      simp

theorem measure_option_grid_bound {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (b h : I → ℝ) (d e m H M : ℝ) (hd : d≤m) (he : m≤e) (hde : d<e) (hH : e-d≤H)
    (hi : ∀ t, Integrable (fun i => optionValue (b i) (h i) t) μ)
    (hl : measureOptionValue μ b h d≤M) (hr : measureOptionValue μ b h e≤M) :
    measureOptionValue μ b h m≤M+H^2/8 := by
  have hp : 0<e-d := sub_pos.mpr hde
  have h1 : 0≤(e-m)/(e-d) := div_nonneg (by linarith) hp.le
  have h2 : 0≤(m-d)/(e-d) := div_nonneg (by linarith) hp.le
  have hsum : (e-m)/(e-d)+(m-d)/(e-d)=1 := by field_simp [hp.ne']; ring
  have hh := measure_option_interp μ b h d e m hd he hde hi
  have hleft := mul_le_mul_of_nonneg_left hl h1
  have hright := mul_le_mul_of_nonneg_left hr h2
  have hs : (e-m)/(e-d)*M+(m-d)/(e-d)*M=M := by rw [← add_mul,hsum,one_mul]
  have herror := grid_interval_error d e m
  have herror' : (e-d)^2/8≤H^2/8 := by nlinarith [mul_nonneg (show 0≤H-(e-d) by linarith) (show 0≤H+(e-d) by linarith)]
  linarith

theorem measure_uniform_fee_rate {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (v : I → ℝ) (T : ℝ) (hT : 0<T) (hv : ∀ i, 0≤v i ∧ v i≤T) :
    (∫ i,uniformFeeRate T (v i) ∂μ)=(∫ i,v i ∂μ)/T := by
  simp_rw [uniform_fee_rate_exact T _ hT (hv _)]
  rw [integral_div]

theorem measure_linked_fee_invasion {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (a c : I → ℝ) (m κ : ℝ) (ha : ∀ i, 0≤a i) (hc : ∀ i, 0≤c i) (hm : 0≤m ∧ m≤1) :
    κ < measureOptionValue μ (fun i => (1+a i)/2) (fun i => (1-a i)^2/8-c i) m ↔
      8*κ < ∫ i, uniformFeeRate (1/8) (optionValue ((1+a i)/2) ((1-a i)^2/8-c i) m) ∂μ := by
  rw [measure_uniform_fee_rate μ _ (1/8) (by norm_num) (fun i => linked_option_cap _ _ _ (ha i) (hc i) hm)]
  unfold measureOptionValue
  constructor <;> intro H <;> linarith

theorem measure_moment_truncation {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (U V : I → ℝ) (k : ℕ) (hk : k≠0) (z lam : ℝ) (hz : z≤1) (hl : 0≤lam)
    (hV : ∀ i, 0≤V i ∧ V i≤U i)
    (hI : Integrable (fun i => truncatedMoment k z (U i) (V i) lam) μ)
    (hJ : Integrable (fun i => rawMoment k z (U i) (V i) lam) μ)
    (hE : Integrable (fun i => edgeIndicator z (U i) lam) μ) :
    |(∫ i,truncatedMoment k z (U i) (V i) lam ∂μ)-
      (∫ i,rawMoment k z (U i) (V i) lam ∂μ)| ≤
      lam^k*(∫ i,edgeIndicator z (U i) lam ∂μ) := by
  rw [← integral_sub hI hJ,← integral_const_mul]
  calc
    _ ≤ ∫ i, |truncatedMoment k z (U i) (V i) lam-rawMoment k z (U i) (V i) lam| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ _ := integral_mono (hI.sub hJ).abs (hE.const_mul _) (fun i => truncation_error_pointwise k hk z (U i) (V i) lam hz (hV i) hl)

theorem measure_stable_estimand {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (U V : I → ℝ) (lam : ℝ) (hl : 0<lam) (hV : ∀ i, 0≤V i ∧ V i≤U i)
    (hR : Integrable (fun i => responsiveMoment (U i) (V i)) μ)
    (h0 : Integrable (fun i => max 0 (1-U i)) μ)
    (h1 : Integrable (fun i => max 0 (1-U i-lam*V i)) μ)
    (hE : Integrable (fun i => edgeIndicator 1 (U i) lam) μ) :
    0≤(∫ i,responsiveMoment (U i) (V i) ∂μ)-
      ((∫ i,max 0 (1-U i) ∂μ)-(∫ i,max 0 (1-U i-lam*V i) ∂μ))/lam ∧
    (∫ i,responsiveMoment (U i) (V i) ∂μ)-
      ((∫ i,max 0 (1-U i) ∂μ)-(∫ i,max 0 (1-U i-lam*V i) ∂μ))/lam ≤
    ∫ i,edgeIndicator 1 (U i) lam ∂μ := by
  let f := fun i : I => responsiveMoment (U i) (V i)-(max 0 (1-U i)-max 0 (1-U i-lam*V i))/lam
  have hf : Integrable f μ := hR.sub ((h0.sub h1).div_const _)
  have he : (∫ i, f i ∂μ) = (∫ i,responsiveMoment (U i) (V i) ∂μ)-
      ((∫ i,max 0 (1-U i) ∂μ)-(∫ i,max 0 (1-U i-lam*V i) ∂μ))/lam := by
    unfold f
    change (∫ i, responsiveMoment (U i) (V i)-((fun i => max 0 (1-U i))-(fun i=>max 0 (1-U i-lam*V i))) i/lam ∂μ)=_
    rw [integral_sub hR ((h0.sub h1).div_const lam),integral_div]
    simp only [Pi.sub_apply]
    rw [integral_sub h0 h1]
  rw [← he]
  constructor
  · exact integral_nonneg (fun i => (stable_estimand_error _ _ _ (hV i) hl).1)
  · exact integral_mono hf hE (fun i => (stable_estimand_error _ _ _ (hV i) hl).2)

end
end ViramelisIV
#print axioms ViramelisIV.measure_option_interp
#print axioms ViramelisIV.measure_option_grid_bound
#print axioms ViramelisIV.measure_uniform_fee_rate
#print axioms ViramelisIV.measure_linked_fee_invasion
#print axioms ViramelisIV.measure_moment_truncation
#print axioms ViramelisIV.measure_stable_estimand
