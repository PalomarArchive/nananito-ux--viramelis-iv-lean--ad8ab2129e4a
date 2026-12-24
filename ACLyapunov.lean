module
public import ACLowerEnergy

@[expose] public section


open Set Filter MeasureTheory Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_lyapunov_quadratic_convergence (m V : ℝ→ℝ) (s r δ C L : ℝ)
    (hδ : 0<δ) (hC : 0≤C)
    (hmb : ∀ t u,s≤t → t≤u → |m u-m t|≤C*(u-t))
    (hVb : ∀ t≥s,L≤V t)
    (hdrop : ∀ a b,s≤a → a≤b → AbsolutelyContinuousOnInterval V a b ∧
      ∀ᵐ u ∂volume,u∈Icc a b → deriv V u≤ -δ*(m u-r)^2) :
    Tendsto m atTop (𝓝 r) := by
  have hanti : ∀ a b,s≤a → a≤b → V b≤V a := by
    intro a b ha hab
    obtain ⟨hac,hd⟩:=hdrop a b ha hab
    have hh := ac_deriv_upper_bound V a b 0 hab hac (by
      filter_upwards [hd] with u hu
      intro hu'
      linarith [hu hu',mul_nonneg hδ.le (sq_nonneg (m u-r))])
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
  have haway : ∀ z∈Icc t (t+τ), ε/2≤|m z-r| := by
    intro z hz
    have hh := hmb t z hts hz.1
    have hh' : C*(z-t)≤C*τ := mul_le_mul_of_nonneg_left (by linarith [hz.2]) hC
    have habs : |m t-r|≤|m z-r|+|m z-m t| := by
      have hh := abs_add_le (m z-r) (m t-m z)
      rw [abs_sub_comm (m t) (m z),show m z-r+(m t-m z)=m t-r by ring] at hh
      exact hh
    linarith
  obtain ⟨hac,hd⟩:=hdrop t (t+τ) hts (by linarith)
  have hseg := ac_deriv_upper_bound V t (t+τ) (-k) (by linarith) hac (by
    filter_upwards [hd] with z hz
    intro hz'
    have hh := hz hz'
    have hd' := haway z hz'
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
#print axioms ViramelisIV.ac_lyapunov_quadratic_convergence
