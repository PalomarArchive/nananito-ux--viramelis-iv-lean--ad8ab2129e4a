module
public import CompactVectorRemainder

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem finite_parameter_family_variation_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ×E→E) (Y : ℝ→ℝ→E) (C : Set (ℝ×E)) (ρ T L : ℝ) (v0 : E)
    (hC : IsCompact C) (hcv : Convex ℝ C)
    (hCD : ∀ z∈C,ContDiffAt ℝ 1 F z) (hρ : 0<ρ) (hT : 0<T) (hL : 0≤L)
    (hY : ∀ p,|p|<ρ → ∀ t∈Icc 0 T,(p,Y p t)∈C ∧ HasDerivAt (Y p) (F (p,Y p t)) t)
    (hYlip : ∀ p,|p|<ρ → ∀ t∈Icc 0 T,‖Y p t-Y 0 t‖≤L*|p|)
    (h0 : HasDerivAt (fun p=>Y p 0) v0 0) :
    ∃ V : ℝ→E,V 0=v0 ∧ ContinuousOn V (Icc 0 T) ∧ (∀ t∈Icc 0 T,HasDerivAt (fun p=>Y p t) (V t) 0) ∧
      ∀ t∈Ioo 0 T,HasDerivAt V ((fderiv ℝ F (0,Y 0 t)) (1,V t)) t := by
  let Lf:=fun t=>fderiv ℝ F (0,Y 0 t)
  let A:=fun t=>if t∈Icc 0 T then (Lf t).comp (ContinuousLinearMap.inr ℝ ℝ E) else 0
  let B:=fun t=>Lf t (1,0)
  let Q:=fun h t=>h⁻¹ • (Y h t-Y 0 t)
  let D:=fun h t=>h⁻¹ • (F (h,Y h t)-F (0,Y 0 t))
  have hCDc : ContinuousOn (fun z=>‖fderiv ℝ F z‖) C := fun z hz=>((hCD z hz).continuousAt_fderiv (by norm_num)).norm.continuousWithinAt
  obtain ⟨K0,hK0⟩ := (hC.image_of_continuousOn hCDc).bddAbove
  let K : ℝ≥0 := ⟨max K0 0,le_max_right _ _⟩
  have hK : ∀ t,‖A t‖≤(K:ℝ) := by
    intro t
    by_cases ht : t∈Icc 0 T
    · simp only [A,ite_eq_left ht]
      apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
      intro x
      have hB := hK0 ⟨(0,Y 0 t),(hY 0 (by simpa using hρ) t ht).1,rfl⟩
      have hK' : ‖Lf t‖≤(K:ℝ) := le_trans hB (le_max_left _ _)
      calc ‖((Lf t).comp (ContinuousLinearMap.inr ℝ ℝ E)) x‖ = ‖Lf t (0,x)‖ := rfl
        _ ≤ ‖Lf t‖*‖((0:ℝ),x)‖ := (Lf t).le_opNorm _
        _ ≤ (K:ℝ)*‖x‖ := by simpa [Prod.norm_def] using mul_le_mul_of_nonneg_right hK' (norm_nonneg x)
    · simp only [A,ite_eq_right ht,norm_zero,K.coe_nonneg]
  have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ),|h|<ρ := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact Metric.eventually_nhds_iff.mpr ⟨ρ,hρ,fun h hh=>by simpa [Real.dist_eq] using hh⟩
  have hne : ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ),h≠0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    simpa using hh
  have hder : ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ),∀ t∈Icc 0 T,HasDerivAt (Q h) (D h t) t := by
    filter_upwards [hsmall] with h hh
    intro t ht
    exact (((hY h hh t ht).2).sub ((hY 0 (by simpa using hρ) t ht).2)).const_smul h⁻¹
  have h0' : Tendsto (fun h=>Q h 0) (𝓝[≠] (0:ℝ)) (𝓝 v0) := by
    simpa [Q] using hasDerivAt_iff_tendsto_slope_zero.mp h0
  have hrem : ∀ e>0,∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ),∀ t∈Icc 0 T,
      dist (D h t) (A t (Q h t)+B t)≤e := by
    intro e he
    let e':=e/(L+1)
    have he' : 0<e' := div_pos he (by linarith)
    obtain ⟨δ,hδ,hR⟩ := compact_convex_uniform_fderiv_remainder F C hC hcv hCD e' he'
    let r:=δ/(L+1)
    have hr : 0<r := div_pos hδ (by linarith)
    have hsmall' : ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ),|h|<r := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact Metric.eventually_nhds_iff.mpr ⟨r,hr,fun h hh=>by simpa [Real.dist_eq] using hh⟩
    filter_upwards [hsmall,hsmall',hne] with h hh hrh hh0
    intro t ht
    have hbase := (hY 0 (by simpa using hρ) t ht).1
    have hpt := (hY h hh t ht).1
    have hl := hYlip h hh t ht
    have hnorm : ‖(h,Y h t)-((0:ℝ),Y 0 t)‖≤(L+1)*|h| := by
      change max |h-0| ‖Y h t-Y 0 t‖≤(L+1)*|h|
      rw [sub_zero,max_le_iff]
      constructor <;> nlinarith [abs_nonneg h,mul_nonneg hL (abs_nonneg h)]
    have hd : dist (h,Y h t) ((0:ℝ),Y 0 t)<δ := by
      rw [dist_eq_norm]
      have h := (lt_div_iff₀ (show 0<L+1 by linarith)).mp hrh
      nlinarith [hnorm]
    have hR' := hR _ hbase _ hpt hd
    have heq : h⁻¹ • ((h,Y h t)-((0:ℝ),Y 0 t))=((1:ℝ),Q h t) := by
      ext <;> simp [Q,smul_eq_mul,hh0]
    have heq' : A t (Q h t)+B t=h⁻¹ • Lf t ((h,Y h t)-((0:ℝ),Y 0 t)) := by
      rw [←map_smul,heq]
      simp only [A,ite_eq_left ht,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,B]
      rw [←map_add]
      congr 1
      ext <;> simp
    rw [dist_eq_norm,heq']
    change ‖h⁻¹ • (F (h,Y h t)-F (0,Y 0 t))-h⁻¹ • Lf t ((h,Y h t)-((0:ℝ),Y 0 t))‖≤e
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_inv]
    have hR'' : ‖F (h,Y h t)-F (0,Y 0 t)-Lf t ((h,Y h t)-((0:ℝ),Y 0 t))‖≤e*|h| := by
      calc _ ≤ e'*‖(h,Y h t)-((0:ℝ),Y 0 t)‖ := hR'
        _ ≤ e'*((L+1)*|h|) := mul_le_mul_of_nonneg_left hnorm he'.le
        _ = e*|h| := by unfold e'; field_simp [show L+1≠0 by linarith]
    calc _ ≤ |h|⁻¹*(e*|h|) := mul_le_mul_of_nonneg_left hR'' (inv_nonneg.mpr (abs_nonneg h))
      _ = e := by field_simp [abs_ne_zero.mpr hh0]
  obtain ⟨V,hV0,hVU,hVp,hVd⟩ := finite_time_approx_linear_variation Q D A B T K v0 hT hK hder h0' hrem
  have hVc : ContinuousOn V (Icc 0 T) := hVU.continuousOn (Filter.Eventually.frequently (by
    filter_upwards [hder] with h hh
    exact fun t ht=>(hh t ht).continuousAt.continuousWithinAt))
  refine ⟨V,hV0,hVc,?_,?_⟩
  · intro t ht
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simpa [Q] using hVp t ht
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have h := hVd t ht
    simp only [A,ite_eq_left ht',B,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply] at h
    rw [←map_add] at h
    simpa using h

end
end ViramelisIV
#print axioms ViramelisIV.finite_parameter_family_variation_continuous
