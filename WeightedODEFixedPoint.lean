module
public import WeightedUnitIntegral

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem smooth_unit_scale_eq (t : ℝ) (u : SmoothUnitInterval) (ht : t∈Icc (0:ℝ) 1) :
    (smoothUnitScale t u:ℝ)=t*(u:ℝ) := by
  change clampReal 0 1 t*(u:ℝ)=_
  rw [clampReal_eq 0 1 t ht]

theorem weighted_integral_ode_fixed_point (n : ℕ) (Y F : C(SmoothUnitInterval,ℝ)) (y : ℝ→ℝ)
    (hy : ∀ t (ht : t∈Icc (0:ℝ) 1),Y ⟨t,ht⟩=y t)
    (hd : ∀ t (ht : t∈Ioo (0:ℝ) 1),HasDerivAt y (F ⟨t,Ioo_subset_Icc_self ht⟩/t) t)
    (hF0 : F ⟨0,by norm_num⟩=0) :
    weightedUnitIntegralCLM n (F+((n:ℝ)+1) • Y)=Y := by
  ext u
  change (∫ t in (0:ℝ)..1,t^n*(F (smoothUnitScale t u)+((n:ℝ)+1)*Y (smoothUnitScale t u)))=Y u
  rcases eq_or_lt_of_le u.2.1 with h0|hu
  · have heu : u=⟨0,by norm_num⟩ := Subtype.ext h0.symm
    have hscale (t:ℝ) : smoothUnitScale t u=u := by apply Subtype.ext; change clampReal 0 1 t*(u:ℝ)=u.val; rw [←h0]; simp
    simp_rw [hscale,heu,hF0,zero_add]
    rw [intervalIntegral.integral_mul_const,integral_pow]
    simp
    field_simp
  · let f:=fun t:ℝ=>t^(n+1)*y (t*(u:ℝ))
    let g:=fun t:ℝ=>t^n*(F (smoothUnitScale t u)+((n:ℝ)+1)*Y (smoothUnitScale t u))
    have hcont0 : Continuous (fun t:ℝ=>t^(n+1)*Y (smoothUnitScale t u)) :=
      weighted_integrand_continuous (n+1) Y u
    have hcont : ContinuousOn f (Icc 0 1) := by
      apply hcont0.continuousOn.congr
      intro t ht
      unfold f
      have hh := hy (smoothUnitScale t u).val (smoothUnitScale t u).2
      change Y (smoothUnitScale t u)=y (smoothUnitScale t u).val at hh
      rw [smooth_unit_scale_eq t u ht] at hh
      rw [←hh]
    have hder : ∀ t∈Ioo (0:ℝ) 1,HasDerivAt f (g t) t := by
      intro t ht
      have ht' : t*(u:ℝ)∈Ioo (0:ℝ) 1 := ⟨mul_pos ht.1 hu,by
        nlinarith [mul_le_mul_of_nonneg_left u.2.2 ht.1.le,ht.2]⟩
      have hscale : smoothUnitScale t u=⟨t*(u:ℝ),Ioo_subset_Icc_self ht'⟩ :=
        Subtype.ext (smooth_unit_scale_eq t u (Ioo_subset_Icc_self ht))
      have hh := (hd _ ht').comp t ((hasDerivAt_id t).mul_const (u:ℝ))
      have hh' := ((hasDerivAt_id t).pow (n+1)).mul hh
      convert hh' using 1 <;> try rfl
      unfold g
      rw [hscale,hy _ _]
      simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,id_eq,Function.comp_apply]
      rw [Pi.pow_apply,id_eq]
      have hAlg (v w : ℝ) : t^n*(v+((n:ℝ)+1)*w) = ((n:ℝ)+1)*t^n*1*w + t^(n+1)*(v/(t*(u:ℝ))*(1*(u:ℝ))) := by
        rw [pow_succ t n]
        field_simp [ht.1.ne',hu.ne']
        ring
      exact hAlg _ _
    have hg : IntervalIntegrable g volume 0 1 := by
      exact (weighted_integrand_continuous n (F+((n:ℝ)+1) • Y) u).intervalIntegrable 0 1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show (0:ℝ)≤1 by norm_num) hcont hder hg
    change (∫ t in (0:ℝ)..1,g t)=Y u
    rw [h]
    unfold f
    simp
    exact (hy u.val u.2).symm

end
end ViramelisIV
#print axioms ViramelisIV.smooth_unit_scale_eq
#print axioms ViramelisIV.weighted_integral_ode_fixed_point
