module
public import SlidingPeriodicOrbit
public import RightLyapunov

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem right_bounded_derivative_lipschitz (f v : ℝ→ℝ) (C : NNReal)
    (hc : Continuous f) (hd : ∀ t,HasDerivWithinAt f (v t) (Ioi t) t)
    (hv : ∀ t,|v t|≤C) : LipschitzWith C f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases le_total x y with h|h
  · rw [dist_comm (f x),dist_comm x,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact right_deriv_abs_bound f v x y C h hc.continuousOn (fun t _=>hd t) (fun t _=>hv t)
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact right_deriv_abs_bound f v y x C h hc.continuousOn (fun t _=>hd t) (fun t _=>hv t)

theorem sliding_periodic_lipschitz (a b H c k η P : ℝ) (x m B : ℝ→ℝ)
    (ha : 0<a) (hb : b<1) (hη : 0<η)
    (h : slidingPeriodicSolution a b H c k η P x m B) :
    (∃ C : NNReal,LipschitzWith C x) ∧ (∃ C : NNReal,LipschitzWith C m) := by
  obtain ⟨_,hcx,hcm,_,hs,hxd,hmd,hB,_,_,_⟩ := h
  have hm : ∀ t,0<m t ∧ m t<1 := fun t=>⟨lt_of_lt_of_le ha (hs t).2.2.1,lt_trans (hs t).2.2.2 hb⟩
  have hX : ∀ t,|X (x t)|≤1 := by
    intro t
    unfold X
    rw [abs_of_nonneg (mul_nonneg (hs t).1.le (sub_nonneg.mpr (hs t).2.1.le))]
    nlinarith [sq_nonneg (x t)]
  have hM : ∀ t,|M (m t)|≤1 := by
    intro t
    unfold M
    rw [abs_of_nonneg (mul_nonneg (hm t).1.le (sub_nonneg.mpr (hm t).2.le))]
    nlinarith [sq_nonneg (m t)]
  have hF : ∀ t,|fullF a c (m t)|≤1+|c| := by
    intro t
    unfold fullF fullGain
    rw [max_eq_right (sub_nonneg.mpr (hs t).2.2.1)]
    calc
      |(1-m t)*(m t-a)/2-c| ≤ |(1-m t)*(m t-a)/2|+|c| := abs_sub _ _
      _ ≤ 1+|c| := by
        rw [abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr (hm t).2.le) (sub_nonneg.mpr (hs t).2.2.1)) (by norm_num))]
        have hh := mul_le_mul_of_nonneg_left (show m t-a≤1 by linarith [(hm t).2]) (show 0≤1-m t by linarith [(hm t).2])
        linarith [(hm t).1]
  have hbb : ∀ t,|activeB b k (x t) (m t)|≤ 2+|k| := by
    intro t
    unfold activeB
    have hh : |k*m t|≤|k| := by
      rw [abs_mul,abs_of_nonneg (hm t).1.le]
      exact mul_le_of_le_one_right (abs_nonneg _) (hm t).2.le
    have hj : |x t*(m t-b)|≤1 := by
      rw [abs_mul,abs_of_nonneg (hs t).1.le,abs_of_nonpos (sub_nonpos.mpr (hs t).2.2.2.le)]
      rw [neg_sub]
      calc
        x t*(b-m t) ≤ 1*(b-m t) := mul_le_mul_of_nonneg_right (hs t).2.1.le (sub_nonneg.mpr (hs t).2.2.2.le)
        _ ≤ 1 := by linarith [(hm t).1,hb]
    calc
      |1/2-k*m t+x t*(m t-b)| ≤ |1/2-k*m t|+|x t*(m t-b)| := abs_add_le _ _
      _ ≤ 2+|k| := by
        have hh' := abs_sub (1/2:ℝ) (k*m t)
        norm_num only [abs_of_nonneg (show 0≤(1/2:ℝ) by norm_num)] at hh'
        linarith
  have hib : ∀ t,|inactiveB k (m t)|≤2+|k| := by
    intro t
    unfold inactiveB
    have hh : |k*m t|≤|k| := by
      rw [abs_mul,abs_of_nonneg (hm t).1.le]
      exact mul_le_of_le_one_right (abs_nonneg _) (hm t).2.le
    have hh' := abs_sub (1/2:ℝ) (k*m t)
    norm_num only [abs_of_nonneg (show 0≤(1/2:ℝ) by norm_num)] at hh'
    linarith
  have hBn : ∀ t,|B t|≤2+|k| := by
    intro t
    rcases eq_or_lt_of_le (hs t).2.2.1 with he|hl
    · have hwall := (hB t).2.2 he.symm
      exact abs_le.mpr ⟨le_trans (abs_le.mp (hbb t)).1 hwall.1,le_trans hwall.2 (abs_le.mp (hib t)).2⟩
    · rw [(hB t).2.1 hl]
      exact hbb t
  let Cx : NNReal := ⟨1+|c|,by positivity⟩
  let Cm : NNReal := ⟨η*(2+|k|),by positivity⟩
  refine ⟨⟨Cx,right_bounded_derivative_lipschitz x _ Cx hcx hxd ?_⟩,⟨Cm,right_bounded_derivative_lipschitz m _ Cm hcm hmd ?_⟩⟩
  · intro t
    change |X (x t)*fullF a c (m t)|≤1+|c|
    rw [abs_mul]
    exact by simpa only [one_mul] using mul_le_mul (hX t) (hF t) (abs_nonneg _) (show (0:ℝ)≤1 by norm_num)
  · intro t
    change |η*M (m t)*B t|≤η*(2+|k|)
    rw [abs_mul,abs_mul,abs_of_nonneg hη.le]
    calc
      η*|M (m t)| * |B t| ≤ η*1*(2+|k|) := mul_le_mul (mul_le_mul_of_nonneg_left (hM t) hη.le) (hBn t) (abs_nonneg _) (by positivity)
      _ = _ := by ring

end
end ViramelisIV
#print axioms ViramelisIV.right_bounded_derivative_lipschitz
#print axioms ViramelisIV.sliding_periodic_lipschitz