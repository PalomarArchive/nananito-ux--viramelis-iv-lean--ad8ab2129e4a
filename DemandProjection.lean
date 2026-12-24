module
public import DepthCutoff

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

def demandIndicator (a c m ρ t : ℝ) : ℝ :=
  if c+t < ρ*max 0 (m-a)/2 then 1 else 0
def projectedDemand (U V lam z : ℝ) : ℝ := if U+lam*V < z then 1 else 0

theorem demand_projection (a c m ρ t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) (hρ : 0 < ρ) :
    demandIndicator a c m ρ t = projectedDemand (a+2*c) (2*c) (1/ρ-1) (m-2*t/ρ) := by
  unfold demandIndicator projectedDemand
  have he : c+t < ρ*max 0 (m-a)/2 ↔ a+2*c+(1/ρ-1)*(2*c) < m-2*t/ρ := by
    have h1 : a+2*c+(1/ρ-1)*(2*c) < m-2*t/ρ ↔ 2*(c+t) < ρ*(m-a) := by
      have h : a+2*c+(1/ρ-1)*(2*c) = a+2*c/ρ := by ring
      rw [h,show ρ*(m-a)=(m-a)*ρ by ring,← div_lt_iff₀ hρ]
      constructor <;> intro hh
      · have he : 2*(c+t)/ρ = 2*c/ρ+2*t/ρ := by ring
        rw [he]
        linarith
      · have he : 2*(c+t)/ρ = 2*c/ρ+2*t/ρ := by ring
        rw [he] at hh
        linarith
    rw [h1]
    by_cases h : 0 ≤ m-a
    · rw [max_eq_right h]
      constructor <;> intro hh <;> linarith
    · rw [max_eq_left (le_of_not_ge h)]
      have hh : ρ*(m-a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ.le (le_of_not_ge h)
      constructor <;> intro hh2 <;> linarith
  simp only [he]

theorem projected_envelope (U V z ρ : ℝ) (_hU : 0 ≤ U) (hV : 0 ≤ V)
    (hVU : V ≤ U) (hρ : 0 < ρ) (hr : ρ ≤ 1) :
    projectedDemand U 0 0 (ρ*z) ≤ projectedDemand U V (1/ρ-1) z ∧
    projectedDemand U V (1/ρ-1) z ≤ projectedDemand U 0 0 z := by
  have hlam : 0 ≤ 1/ρ-1 := by rw [sub_nonneg]; exact (le_div_iff₀ hρ).mpr (by linarith)
  have hlow : U ≤ U+(1/ρ-1)*V := by nlinarith [mul_nonneg hlam hV]
  have hhigh : U+(1/ρ-1)*V ≤ U/ρ := by
    have h := mul_le_mul_of_nonneg_left hVU hlam
    have he : U+(1/ρ-1)*U=U/ρ := by ring
    linarith
  have hleft : U < ρ*z → U+(1/ρ-1)*V < z := fun h =>
    lt_of_le_of_lt hhigh ((div_lt_iff₀ hρ).mpr (by simpa [mul_comm] using h))
  have hright : U+(1/ρ-1)*V < z → U < z := fun h => lt_of_le_of_lt hlow h
  unfold projectedDemand
  simp only [zero_mul,add_zero]
  constructor <;> split <;> split <;> norm_num <;> tauto

theorem projected_envelope_finite {A : Type*} [Fintype A]
    (w U V : A → ℝ) (hw : probabilityVector w) (hU : ∀ i, 0 ≤ U i)
    (hV : ∀ i, 0 ≤ V i) (hVU : ∀ i, V i ≤ U i) (z ρ : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ 1) :
    (∑ i, w i*projectedDemand (U i) 0 0 (ρ*z)) ≤
      (∑ i, w i*projectedDemand (U i) (V i) (1/ρ-1) z) ∧
    (∑ i, w i*projectedDemand (U i) (V i) (1/ρ-1) z) ≤
      (∑ i, w i*projectedDemand (U i) 0 0 z) := by
  constructor <;> apply Finset.sum_le_sum <;> intro i hi
  · exact mul_le_mul_of_nonneg_left (projected_envelope _ _ _ _ (hU i) (hV i) (hVU i) hρ hr).1 (hw.1 i)
  · exact mul_le_mul_of_nonneg_left (projected_envelope _ _ _ _ (hU i) (hV i) (hVU i) hρ hr).2 (hw.1 i)

theorem projection_lower_sharp (U z ρ : ℝ) (hρ : 0 < ρ) :
    projectedDemand U U (1/ρ-1) z = projectedDemand U 0 0 (ρ*z) := by
  unfold projectedDemand
  rw [show U+(1/ρ-1)*U=U/ρ by ring]
  simp [div_lt_iff₀ hρ,mul_comm]

theorem projection_upper_sharp (U z ρ : ℝ) :
    projectedDemand U 0 (1/ρ-1) z = projectedDemand U 0 0 z := by simp [projectedDemand]

theorem invisible_type (U V lam z : ℝ) (hU : 1 ≤ U) (hV : 0 ≤ V) (hl : 0 ≤ lam) (hz : z ≤ 1) :
    projectedDemand U V lam z = 0 := by
  unfold projectedDemand
  have hh : ¬ U+lam*V < z := by nlinarith [mul_nonneg hl hV]
  simp [hh]

theorem threshold_mean_bounds {A : Type*} [Fintype A]
    (w e : A → ℝ) (B : ℝ) (hw : probabilityVector w)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ B) :
    (∑ i, w i*(if (1/3:ℝ)<e i then 1 else 0))/3 ≤ ∑ i,w i*e i ∧
    (∑ i,w i*e i) ≤ (1-(∑ i,w i*(if (1/3:ℝ)<e i then 1 else 0)))/3 +
      B*(∑ i,w i*(if (1/3:ℝ)<e i then 1 else 0)) := by
  let f : A → ℝ := fun i => if (1/3:ℝ)<e i then 1 else 0
  have hlow : ∀ i, f i/3 ≤ e i := by
    intro i
    unfold f
    split
    · linarith
    · have hh := (he i).1
      linarith
  have hhigh : ∀ i, e i ≤ (1-f i)/3+B*f i := by
    intro i
    unfold f
    split
    · have hh := (he i).2
      linarith
    · linarith
  change (∑ i, w i*f i)/3 ≤ ∑ i,w i*e i ∧
    (∑ i,w i*e i) ≤ (1-(∑ i,w i*f i))/3+B*(∑ i,w i*f i)
  constructor
  · have hh : (∑ i, w i*f i)/3 = ∑ i, w i*(f i/3) := by
      rw [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hh]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hlow i) (hw.1 i))
  · calc
      _ ≤ ∑ i, w i*((1-f i)/3+B*f i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hhigh i) (hw.1 i))
      _ = ∑ i, ((w i - w i*f i)*(1/3) + B*(w i*f i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,hw.2,← Finset.mul_sum]
        ring

end
end ViramelisIV
#print axioms ViramelisIV.demand_projection
#print axioms ViramelisIV.projected_envelope
#print axioms ViramelisIV.projected_envelope_finite
#print axioms ViramelisIV.projection_lower_sharp
#print axioms ViramelisIV.projection_upper_sharp
#print axioms ViramelisIV.invisible_type
#print axioms ViramelisIV.threshold_mean_bounds
