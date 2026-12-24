module
public import ClippedExitSideOrder
public import DirectionalNearbyInside
public import ShootingSensitivityRich
public import CriticalParameterLimit

@[expose] public section


open Set Filter Metric MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem identical_clipped_paths (Z W : ℝ→ℝ×ℝ) (A N b H c k η : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A) (hAN : A≤N) (hNb : N<b) (hη : 0<η)
    (h0 : Z 0=W 0)
    (hZ : ∀ t,HasDerivAt Z (clippedShootingField A N b H c k η (Z t)) t)
    (hW : ∀ t,HasDerivAt W (clippedShootingField A N b H c k η (W t)) t) :
    ∀ t≥0,Z t=W t := by
  obtain ⟨K,L,hLip,_⟩ := clampRect_extension (shootingVector b H c k η) A N hAN
    (shootingVector_contDiffOn b H c k η A N hb hA hNb hη)
  have hcZ : Continuous Z := continuous_iff_continuousAt.mpr fun t=>(hZ t).continuousAt
  have hcW : Continuous W := continuous_iff_continuousAt.mpr fun t=>(hW t).continuousAt
  intro t ht
  have h := right_lipschitz_ode_unique (clippedShootingField A N b H c k η) K (fun t=>(Z t).1) (fun t=>(Z t).2)
    (fun t=>(W t).1) (fun t=>(W t).2) 0 t hLip hcZ.fst hcZ.snd hcW.fst hcW.snd (Prod.mk.inj h0)
    (fun t _=>((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hZ t)).hasDerivWithinAt)
    (fun t _=>((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hZ t)).hasDerivWithinAt)
    (fun t _=>((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hW t)).hasDerivWithinAt)
    (fun t _=>((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hW t)).hasDerivWithinAt)
  exact Prod.ext (h t ⟨ht,le_rfl⟩).1 (h t ⟨ht,le_rfl⟩).2

theorem directional_perturbed_hi (ell : ℝ→ℝ) (a b l k κ N : ℝ)
    (ha : 0<a ∧ a<l) (hl : l<shootingN a k ∧ shootingN a k<N ∧ N<b)
    (hk : k∈Ioo (shootingDl a l) (shootingK0 b)) (hk1 : k<1)
    (hell : ContinuousAt ell 0) (hell0 : ell 0=l) :
    ∃ hi, k<hi ∧ hi<shootingK0 b ∧ shootingN a hi<N ∧
      ∃ δ>0,∀ p,|p|<δ →
        a<ell p ∧ ell p<N ∧
        hi∈Ioo (shootingDl a (ell p)) (shootingK0 b) ∧ k+κ*p∈Ioo (shootingDl a (ell p)) hi := by
  have hnC : ContinuousAt (shootingN a) k := (shootingN_continuous_below_one a k hk1).continuousAt (Iio_mem_nhds hk1)
  have hnE : ∀ᶠ j in 𝓝 k,shootingN a j<N := hnC.eventually_lt continuousAt_const hl.2.1
  obtain ⟨r,hr,hrB⟩ := Metric.eventually_nhds_iff.mp hnE
  let hi:=k+min (r/2) ((shootingK0 b-k)/2)
  have hki : k<hi := by unfold hi; exact lt_add_of_pos_right _ (lt_min (by positivity) (div_pos (sub_pos.mpr hk.2) (by norm_num)))
  have hiK : hi<shootingK0 b := by unfold hi; linarith [min_le_right (r/2) ((shootingK0 b-k)/2),hk.2]
  have hiN : shootingN a hi<N := hrB (by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hki.le)]
    unfold hi
    linarith [min_le_left (r/2) ((shootingK0 b-k)/2)])
  have hdl : ContinuousAt (fun p=>shootingDl a (ell p)) 0 := by
    unfold shootingDl
    have hh : ContinuousAt (fun p=>a/(2*ell p)) 0 := continuousAt_const.div (hell.const_mul 2) (by rw [hell0]; linarith [ha.1,ha.2] : 2*ell 0≠0)
    exact continuousAt_const.sub hh
  have hkp : ContinuousAt (fun p:ℝ=>k+κ*p) 0 := by fun_prop
  have e1 : ∀ᶠ p in 𝓝 0,a<ell p := continuousAt_const.eventually_lt hell (by rw [hell0]; exact ha.2)
  have e2 : ∀ᶠ p in 𝓝 0,ell p<N := hell.eventually_lt continuousAt_const (by rw [hell0]; exact lt_trans hl.1 hl.2.1)
  have e3 : ∀ᶠ p in 𝓝 0,shootingDl a (ell p)<k+κ*p := hdl.eventually_lt hkp (by rw [hell0,mul_zero,add_zero]; exact hk.1)
  have e4 : ∀ᶠ p in 𝓝 0,k+κ*p<hi := hkp.eventually_lt continuousAt_const (by simpa using hki)
  obtain ⟨δ,hδ,hδB⟩ := Metric.eventually_nhds_iff.mp (e1.and (e2.and (e3.and e4)))
  refine ⟨hi,hki,hiK,hiN,δ,hδ,?_⟩
  intro p hp
  obtain ⟨h1,h2,h3,h4⟩ := hδB (by rw [Real.dist_eq,sub_zero]; exact hp)
  exact ⟨h1,h2,⟨lt_trans h3 h4,hiK⟩,⟨h3,h4⟩⟩

end
end ViramelisIV
#print axioms ViramelisIV.identical_clipped_paths
#print axioms ViramelisIV.directional_perturbed_hi