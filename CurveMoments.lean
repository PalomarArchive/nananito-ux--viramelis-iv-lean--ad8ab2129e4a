module
public import IdentificationLimit
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section


open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ViramelisIV
noncomputable section

def projectionCurve {I : Type*} [MeasurableSpace I] (μ : Measure I) (U V : I → ℝ)
    (lam z : ℝ) : ℝ := (μ {i | U i+lam*V i<z}).toReal

theorem positive_power_inverse_on_unit (k : ℕ) (hk : k≠0) (t : ℝ) (ht : 0<t ∧ t<1) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ r^k=t := by
  have hc : ContinuousOn (fun x : ℝ=>x^k) (Icc 0 1) := (continuous_id.pow k).continuousOn
  have hh := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hc
  have ht' : t∈Icc ((fun x : ℝ=>x^k) 0) ((fun x : ℝ=>x^k) 1) := by
    simp [zero_pow hk,ht.1.le,ht.2.le]
  obtain ⟨r,hr,he⟩ := hh ht'
  refine ⟨r,?_,?_,he⟩
  · have hn : r≠0 := by
      intro h
      subst r
      simp [zero_pow hk] at he
      linarith [ht.1]
    exact lt_of_le_of_ne hr.1 hn.symm
  · have hn : r≠1 := by
      intro h
      subst r
      simp at he
      linarith [ht.2]
    exact lt_of_le_of_ne hr.2 hn

theorem power_tail_set {I : Type*} (U V : I → ℝ) (k : ℕ) (hk : k≠0)
    (z lam r : ℝ) (hr : 0<r) :
    {i | r^k<truncatedMoment k z (U i) (V i) lam}={i | U i+lam*V i<z-r} := by
  ext i
  change r^k<(max 0 (z-U i-lam*V i))^k ↔ U i+lam*V i<z-r
  rw [pow_lt_pow_iff_left₀ hr.le (le_max_left _ _) hk,lt_max_iff]
  constructor
  · rintro (h|h)
    · linarith
    · linarith
  · intro h
    exact Or.inr (by linarith)

theorem truncated_moment_cap (k : ℕ) (z U V lam : ℝ)
    (hz : z≤1) (hV : 0≤V ∧ V≤U) (hl : 0≤lam) :
    0≤truncatedMoment k z U V lam ∧ truncatedMoment k z U V lam≤1 := by
  unfold truncatedMoment
  have h : max 0 (z-U-lam*V)≤1 := by
    apply max_le (by norm_num)
    nlinarith [mul_nonneg hl hV.1,hV.1,hV.2]
  exact ⟨pow_nonneg (le_max_left _ _) _,pow_le_one₀ (le_max_left _ _) h⟩

theorem curves_determine_truncated_moments
    {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J)
    (U V : I → ℝ) (U' V' : J → ℝ)
    (k : ℕ) (hk : k≠0) (z lam : ℝ) (hz : 0≤z ∧ z≤1) (hl : 0≤lam)
    (hV : ∀ i, 0≤V i ∧ V i≤U i) (hV' : ∀ i, 0≤V' i ∧ V' i≤U' i)
    (hM : Integrable (fun i=>truncatedMoment k z (U i) (V i) lam) μ)
    (hM' : Integrable (fun i=>truncatedMoment k z (U' i) (V' i) lam) ν)
    (hObs : ∀ t, 0≤t → t≤1 → projectionCurve μ U V lam t=projectionCurve ν U' V' lam t) :
    (∫ i, truncatedMoment k z (U i) (V i) lam ∂μ)=
    (∫ i, truncatedMoment k z (U' i) (V' i) lam ∂ν) := by
  rw [hM.integral_eq_integral_meas_lt (ae_of_all _ (fun i => (truncated_moment_cap k z _ _ lam hz.2 (hV i) hl).1)),
      hM'.integral_eq_integral_meas_lt (ae_of_all _ (fun i => (truncated_moment_cap k z _ _ lam hz.2 (hV' i) hl).1))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htp : 0<t := ht
  by_cases ht1 : 1≤t
  · have he : {i | t<truncatedMoment k z (U i) (V i) lam}=∅ := by
      ext i
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact not_lt_of_ge (le_trans (truncated_moment_cap k z _ _ lam hz.2 (hV i) hl).2 ht1)
    have he' : {i | t<truncatedMoment k z (U' i) (V' i) lam}=∅ := by
      ext i
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact not_lt_of_ge (le_trans (truncated_moment_cap k z _ _ lam hz.2 (hV' i) hl).2 ht1)
    rw [he,he']
    simp
  · obtain ⟨r,hr,hr1,hrk⟩ := positive_power_inverse_on_unit k hk t ⟨htp,lt_of_not_ge ht1⟩
    rw [← hrk,power_tail_set U V k hk z lam r hr,power_tail_set U' V' k hk z lam r hr]
    by_cases h : 0≤z-r
    · exact hObs (z-r) h (by linarith [hz.2])
    · have he : {i | U i+lam*V i<z-r}=∅ := by
        ext i
        simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
        intro hh
        have hprod := mul_nonneg hl (hV i).1
        linarith [(hV i).1,(hV i).2]
      have he' : {i | U' i+lam*V' i<z-r}=∅ := by
        ext i
        simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
        intro hh
        have hprod := mul_nonneg hl (hV' i).1
        linarith [(hV' i).1,(hV' i).2]
      rw [he,he']
      simp

end
end ViramelisIV
#print axioms ViramelisIV.positive_power_inverse_on_unit
#print axioms ViramelisIV.power_tail_set
#print axioms ViramelisIV.truncated_moment_cap
#print axioms ViramelisIV.curves_determine_truncated_moments
