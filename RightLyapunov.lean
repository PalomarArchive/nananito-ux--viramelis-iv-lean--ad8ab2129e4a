module
public import LowerWallConvergence

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem right_deriv_upper_bound (f v : ℝ→ℝ) (s t C : ℝ)
    (hst : s≤t) (hc : ContinuousOn f (Icc s t))
    (hd : ∀ u∈Ioo s t,HasDerivWithinAt f (v u) (Ioi u) u)
    (hB : ∀ u∈Ioo s t,v u≤C) :
    f t-f s≤C*(t-s) := by
  have hi : IntegrableOn (fun _ : ℝ=>C) (Icc s t) volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst hc hd hi hB
  simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using h

theorem right_deriv_lower_bound (f v : ℝ→ℝ) (s t C : ℝ)
    (hst : s≤t) (hc : ContinuousOn f (Icc s t))
    (hd : ∀ u∈Ioo s t,HasDerivWithinAt f (v u) (Ioi u) u)
    (hB : ∀ u∈Ioo s t,C≤v u) :
    C*(t-s)≤f t-f s := by
  have h := right_deriv_upper_bound (fun u=>-f u) (fun u=>-v u) s t (-C) hst hc.neg
    (fun u hu=>(hd u hu).neg) (fun u hu=>neg_le_neg (hB u hu))
  linarith

theorem right_deriv_abs_bound (f v : ℝ→ℝ) (s t C : ℝ)
    (hst : s≤t) (hc : ContinuousOn f (Icc s t))
    (hd : ∀ u∈Ioo s t,HasDerivWithinAt f (v u) (Ioi u) u)
    (hB : ∀ u∈Ioo s t,|v u|≤C) :
    |f t-f s|≤C*(t-s) := by
  have h1 := right_deriv_upper_bound f v s t C hst hc hd (fun u hu=>(abs_le.mp (hB u hu)).2)
  have h2 := right_deriv_lower_bound f v s t (-C) hst hc hd (fun u hu=>(abs_le.mp (hB u hu)).1)
  exact abs_le.mpr ⟨by linarith,h1⟩

theorem right_lyapunov_quadratic_convergence (m V m' V' : ℝ→ℝ)
    (s r δ C L : ℝ) (hδ : 0<δ) (hC : 0≤C)
    (hmcont : ContinuousOn m (Ici s)) (hVcont : ContinuousOn V (Ici s))
    (hm : ∀ t≥s, HasDerivWithinAt m (m' t) (Ioi t) t)
    (hV : ∀ t≥s, HasDerivWithinAt V (V' t) (Ioi t) t)
    (hmb : ∀ t≥s, |m' t|≤C)
    (hVb : ∀ t≥s, L≤V t)
    (hdrop : ∀ t≥s,V' t≤ -δ*(m t-r)^2) :
    Tendsto m atTop (𝓝 r) := by
  have hanti : ∀ a b, s≤a → a≤b → V b≤V a := by
    intro a b ha hab
    have hh := right_deriv_upper_bound V V' a b 0 hab (hVcont.mono (fun u hu=>le_trans ha hu.1))
      (fun z hz=>hV z (le_trans ha hz.1.le)) (fun z hz=>by nlinarith [hdrop z (le_trans ha hz.1.le),mul_nonneg hδ.le (sq_nonneg (m z-r))])
    linarith
  let S := V '' Ici s
  have hS : S.Nonempty := ⟨V s,⟨s,mem_Ici.mpr le_rfl,rfl⟩⟩
  have hSB : BddBelow S := ⟨L,by rintro _ ⟨t,ht,rfl⟩; exact hVb t ht⟩
  let c0 := sInf S
  have hinf : ∀ t≥s,c0≤V t := fun t ht=>csInf_le hSB ⟨t,ht,rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let τ := ε/(2*(C+1))
  have hτ : 0<τ := div_pos hε (by linarith)
  have hτC : C*τ≤ε/2 := by
    have hh : τ*(2*(C+1))=ε := div_mul_cancel₀ _ (by linarith : 2*(C+1)≠0)
    nlinarith
  let k := δ*(ε/2)^2
  have hk : 0<k := by unfold k; positivity
  have hgap : c0<c0+k*τ := by nlinarith [mul_pos hk hτ]
  obtain ⟨w,hw,hwt⟩ := exists_lt_of_csInf_lt hS hgap
  obtain ⟨T,hT,rfl⟩ := hw
  filter_upwards [eventually_ge_atTop T] with t ht
  have hts : s≤t := le_trans hT ht
  have hVt := hanti T t hT ht
  rw [Real.dist_eq]
  by_contra hn
  push Not at hn
  have haway : ∀ z∈Ioo t (t+τ), ε/2≤|m z-r| := by
    intro z hz
    have hh := right_deriv_abs_bound m m' t z C hz.1.le
      (hmcont.mono (fun u hu=>le_trans hts hu.1))
      (fun u hu=>hm u (le_trans hts hu.1.le))
      (fun u hu=>hmb u (le_trans hts hu.1.le))
    have hh' : C*(z-t)≤C*τ := mul_le_mul_of_nonneg_left (by linarith [hz.2]) hC
    have habs : |m t-r|≤|m z-r|+|m z-m t| := by
      have hh := abs_add_le (m z-r) (m t-m z)
      rw [abs_sub_comm (m t) (m z),show m z-r+(m t-m z)=m t-r by ring] at hh
      exact hh
    linarith
  have hseg := right_deriv_upper_bound V V' t (t+τ) (-k) (by linarith)
    (hVcont.mono (fun u hu=>le_trans hts hu.1))
    (fun z hz=>hV z (le_trans hts hz.1.le)) (by
      intro z hz
      have hh := hdrop z (le_trans hts hz.1.le)
      have hd' := haway z hz
      have hsquare : (ε/2)^2≤(m z-r)^2 := by
        have hsq := sq_abs (m z-r)
        nlinarith [mul_nonneg (show 0≤|m z-r|-ε/2 by linarith) (show 0≤|m z-r|+ε/2 by positivity)]
      have hh2 := mul_le_mul_of_nonneg_left hsquare hδ.le
      unfold k
      linarith)
  have hh := hinf (t+τ) (by linarith)
  nlinarith

end
end ViramelisIV
#print axioms ViramelisIV.right_deriv_upper_bound
#print axioms ViramelisIV.right_deriv_lower_bound
#print axioms ViramelisIV.right_deriv_abs_bound
#print axioms ViramelisIV.right_lyapunov_quadratic_convergence
