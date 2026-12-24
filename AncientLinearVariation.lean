module
public import AncientParameterFamily

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem scalar_linear_global_solution (A B : ℝ→ℝ) (hA : Continuous A) (hB : Continuous B) :
    ∀ s q,∃ z : ℝ→ℝ,z s=q ∧ ∀ t,HasDerivAt z (A t*z t+B t) t := by
  intro s q
  let I:=fun t=>∫ u in s..t,A u
  have hI : ∀ t,HasDerivAt I (A t) t := fun t=>
    intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable s t)
      hA.stronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  have hIc : Continuous I := continuous_iff_continuousAt.mpr fun t=>(hI t).continuousAt
  let E:=fun t=>Real.exp (I t)
  have hE : ∀ t,HasDerivAt E (E t*A t) t := fun t=>(hI t).exp
  have hEc : Continuous E := Real.continuous_exp.comp hIc
  have hEp : ∀ t,0<E t := fun _=>Real.exp_pos _
  let f:=fun t=>B t/E t
  have hfc : Continuous f := hB.div hEc (fun t=>(hEp t).ne')
  let J:=fun t=>∫ u in s..t,f u
  have hJ : ∀ t,HasDerivAt J (f t) t := fun t=>
    intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable s t)
      hfc.stronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
  let z:=fun t=>E t*(q+J t)
  have hz : z s=q := by simp [z,E,I,J]
  refine ⟨z,hz,?_⟩
  intro t
  convert (hE t).mul ((hJ t).const_add q) using 1
  unfold z f
  field_simp [(hEp t).ne']

theorem bounded_ancient_linear_variation (A B : ℝ→ℝ) (T β L M : ℝ)
    (hβ : 0<β) (hL : 0≤L) (hM : 0≤M)
    (hA : Continuous A) (hB : Continuous B)
    (hAneg : ∀ t≤T,A t≤ -β)
    (hAb : ∀ t,|A t|≤L)
    (hBb : ∀ t≤T,|B t|≤M) :
    ∃ v : ℝ→ℝ,(∀ t≤T,|v t|≤M/β+1) ∧ ∀ t<T,HasDerivAt v (A t*v t+B t) t := by
  let R:=M/β+1
  have hR : 0<R := by unfold R; linarith [div_nonneg hM hβ.le]
  let F:=fun t z=>A t*z+B t
  let K : ℝ≥0 := ⟨L,hL⟩
  have hLip : ∀ t,LipschitzWith K (F t) := by
    intro t
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Real.dist_eq,Real.dist_eq]
    unfold F
    rw [show A t*z+B t-(A t*w+B t)=A t*(z-w) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right (hAb t) (abs_nonneg _)
  have hwall : ∀ t≤T,0<F t (-R) ∧ F t R<0 := by
    intro t ht
    have hh := abs_le.mp (hBb t ht)
    have h1 := mul_le_mul_of_nonneg_right (hAneg t ht) hR.le
    have h2 : β*R=M+β := by unfold R; field_simp [hβ.ne']
    unfold F
    constructor <;> nlinarith [hh.1,hh.2]
  have hcontract : ∀ t≤T,∀ p∈Icc (-R) R,∀ q∈Icc (-R) R,(p-q)*(F t p-F t q)≤ -β*(p-q)^2 := by
    intro t ht p _ q _
    unfold F
    nlinarith [mul_le_mul_of_nonneg_right (hAneg t ht) (sq_nonneg (p-q))]
  obtain ⟨v,hv,hvd⟩ := ancient_bounded_solution_exists F T (-R) R β 0 K (by linarith) hβ
    ⟨by linarith, hR⟩ hwall hcontract hLip (scalar_linear_global_solution A B hA hB)
  exact ⟨v,fun t ht=>abs_le.mpr (hv t ht),hvd⟩

end
end ViramelisIV
#print axioms ViramelisIV.scalar_linear_global_solution
#print axioms ViramelisIV.bounded_ancient_linear_variation
