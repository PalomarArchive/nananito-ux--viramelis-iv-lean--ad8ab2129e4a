module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import UnitPrimitiveCLM

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem finite_unit_primitive_ode (W F : C(SmoothUnitInterval,ℝ)) (y:ℝ→ℝ)
    (hy : ∀ t (ht:t∈Icc (0:ℝ) 1),W ⟨t,ht⟩=y t)
    (hd : ∀ t (ht:t∈Ioo (0:ℝ) 1),HasDerivAt y (F ⟨t,Ioo_subset_Icc_self ht⟩) t) :
    W=ContinuousMap.const SmoothUnitInterval (y 0)+unitPrimitiveCLM F := by
  ext u
  change W u=y 0+unitPrimitiveCLM F u
  rw [unit_primitive_eval]
  rcases eq_or_lt_of_le u.2.1 with h0|hu
  · have he:u=⟨0,by norm_num⟩ := Subtype.ext h0.symm
    rw [←h0,zero_mul,add_zero,he]
    exact hy 0 _
  · let f:=fun t:ℝ=>y (t*(u:ℝ))
    let g:=fun t:ℝ=>F (smoothUnitScale t u)*(u:ℝ)
    have hscaleC : Continuous (fun t:ℝ=>smoothUnitScale t u) :=
      smooth_unit_scale_continuous.comp (continuous_const.prodMk continuous_id)
    have hcont0 : Continuous (fun t:ℝ=>W (smoothUnitScale t u)) := W.continuous.comp hscaleC
    have hc : ContinuousOn f (Icc 0 1) := by
      apply hcont0.continuousOn.congr
      intro t ht
      unfold f
      have hh := hy (smoothUnitScale t u).val (smoothUnitScale t u).2
      change W (smoothUnitScale t u)=y (smoothUnitScale t u).val at hh
      rw [smooth_unit_scale_eq t u ht] at hh
      exact hh.symm
    have hder : ∀ t∈Ioo (0:ℝ) 1,HasDerivAt f (g t) t := by
      intro t ht
      have ht' : t*(u:ℝ)∈Ioo (0:ℝ) 1 := ⟨mul_pos ht.1 hu,by
        nlinarith [mul_le_mul_of_nonneg_left u.2.2 ht.1.le,ht.2]⟩
      have he : smoothUnitScale t u=⟨t*(u:ℝ),Ioo_subset_Icc_self ht'⟩ :=
        Subtype.ext (smooth_unit_scale_eq t u (Ioo_subset_Icc_self ht))
      have hh := (hd _ ht').comp t ((hasDerivAt_id t).mul_const (u:ℝ))
      unfold g
      rw [he]
      convert hh using 1 <;> try rfl
      ring
    have hg : IntervalIntegrable g volume 0 1 := ((F.continuous.comp hscaleC).mul continuous_const).intervalIntegrable 0 1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num: (0:ℝ)≤1) hc hder hg
    unfold f g at h
    rw [intervalIntegral.integral_mul_const,one_mul,zero_mul] at h
    rw [hy u.val u.2]
    linarith

end
end ViramelisIV
#print axioms ViramelisIV.finite_unit_primitive_ode
