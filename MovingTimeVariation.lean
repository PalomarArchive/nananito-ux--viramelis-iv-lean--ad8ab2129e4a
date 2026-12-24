module
public import TripleAncientDerivative

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem scalar_moving_time_variation (Y D : ℝ→ℝ→ℝ) (σ : ℝ→ℝ) (ρ t0 v w : ℝ)
    (hρ : 0<ρ) (ht0 : t0<0)
    (hY : ∀ p,|p|<ρ → ∀ t<0,HasDerivAt (Y p) (D p t) t)
    (hD : ContinuousAt (fun z:ℝ×ℝ=>D z.1 z.2) (0,t0))
    (hσ0 : σ 0=t0) (hσ : HasDerivAt σ w 0)
    (hV : HasDerivAt (fun p=>Y p t0) v 0) :
    HasDerivAt (fun p=>Y p (σ p)) (v+w*D 0 t0) 0 := by
  let R:=fun p=>if σ p=t0 then D 0 t0 else (Y p (σ p)-Y p t0)/(σ p-t0)
  have hR : Tendsto R (𝓝 (0:ℝ)) (𝓝 (D 0 t0)) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    obtain ⟨δ,hδ,hδB⟩ := Metric.eventually_nhds_iff.mp
      (Metric.tendsto_nhds.mp hD.tendsto (e/2) (by positivity))
    let r:=min δ (min ρ (-t0/2))
    have hr : 0<r := lt_min hδ (lt_min hρ (by linarith))
    have hp : ∀ᶠ p : ℝ in 𝓝 0, |p|<r := Metric.eventually_nhds_iff.mpr ⟨r,hr,fun p hp=>by simpa [Real.dist_eq] using hp⟩
    have hs : ∀ᶠ p : ℝ in 𝓝 0, |σ p-t0|<r := by
      have hh := Metric.tendsto_nhds.mp hσ.continuousAt.tendsto r hr
      rw [hσ0] at hh
      simpa only [Real.dist_eq] using hh
    filter_upwards [hp,hs] with p hp hs
    by_cases h : σ p=t0
    · simp [R,h,he]
    · have hpρ : |p|<ρ := lt_of_lt_of_le hp (le_trans (min_le_right _ _) (min_le_left _ _))
      have ht (t : ℝ) (ht : t∈uIcc t0 (σ p)) : t<0 := by
        have hdist := uIcc_distance_left t0 (σ p) t ht
        have hsmall := lt_of_le_of_lt hdist (lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_right _ _)))
        linarith [(abs_lt.mp hsmall).2]
      have hDb : ∀ t∈uIcc t0 (σ p),|D p t-D 0 t0|≤e/2 := by
        intro t ht
        have hdt := uIcc_distance_left t0 (σ p) t ht
        have hb := hδB (y:=(p,t)) (by
          rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
          exact ⟨lt_of_lt_of_le hp (min_le_left _ _),lt_of_le_of_lt hdt (lt_of_lt_of_le hs (min_le_left _ _))⟩)
        simpa only [Real.dist_eq] using hb.le
      have heR := scalar_uniform_first_order_remainder (Y p) (D p) t0 (σ p) (D 0 t0) (e/2) (by positivity)
        (fun t ht'=>(hY p hpρ t (ht t ht')).continuousAt.continuousWithinAt)
        (fun t ht'=>hY p hpρ t (ht t ht')) hDb
      rw [Real.dist_eq]
      simp only [R,ite_eq_right h]
      have hsub : (Y p (σ p)-Y p t0)/(σ p-t0)-D 0 t0 =
          (Y p (σ p)-Y p t0-D 0 t0*(σ p-t0))/(σ p-t0) := by field_simp [sub_ne_zero.mpr h]
      rw [hsub,abs_div]
      have hle := (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mpr heR
      linarith
  have hσ' : Tendsto (fun p=>(σ p-t0)/p) (𝓝[≠] (0:ℝ)) (𝓝 w) := by
    simpa [hσ0,div_eq_mul_inv,mul_comm] using hasDerivAt_iff_tendsto_slope_zero.mp hσ
  have hV' : Tendsto (fun p=>(Y p t0-Y 0 t0)/p) (𝓝[≠] (0:ℝ)) (𝓝 v) := by
    simpa [div_eq_mul_inv,mul_comm] using hasDerivAt_iff_tendsto_slope_zero.mp hV
  have hlim := hV'.add (hσ'.mul (hR.mono_left nhdsWithin_le_nhds))
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply hlim.congr'
  filter_upwards with p
  simp only [zero_add,hσ0,smul_eq_mul]
  have hEq : R p*(σ p-t0)=Y p (σ p)-Y p t0 := by
    by_cases h : σ p=t0
    · simp [R,h]
    · simp only [R,ite_eq_right h]
      field_simp [sub_ne_zero.mpr h]
  calc (Y p t0-Y 0 t0)/p+(σ p-t0)/p*R p =
      (Y p t0-Y 0 t0+R p*(σ p-t0))/p := by ring
    _ = p⁻¹*(Y p (σ p)-Y 0 t0) := by rw [hEq]; ring

end
end ViramelisIV
#print axioms ViramelisIV.scalar_moving_time_variation
