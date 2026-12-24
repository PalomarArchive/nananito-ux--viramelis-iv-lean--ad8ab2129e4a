module
public import ParamShootingFderiv

@[expose] public section


open Set Filter MeasureTheory
namespace ViramelisIV
noncomputable section

theorem normalized_shooting_variation (x m : ℝ→ℝ) (V : ℝ→ℝ×ℝ) (t b H c k η κ χ : ℝ)
    (hb : 0<b ∧ b<1) (hm : 0<m t ∧ m t<b) (hη : 0<η) (hx : 0<x t ∧ x t<1)
    (hxd : HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hV : HasDerivAt V ((fderiv ℝ (paramShooting b H c k η κ χ) (0,(x t,m t))) (1,V t)) t) :
    HasDerivAt (fun s=>(V s).1/X (x s))
      (shootingGD b H c η (m t)*(V t).2-χ/(η*M (m t)*(b-m t))) t ∧
    HasDerivAt (fun s=>(V s).2)
      (shootingSlope b k (m t)*(V t).2-X (x t)*((V t).1/X (x t))-κ*shootingH b (m t)) t := by
  have hv := param_shooting_fderiv_formula b H c k η κ χ (x t) (m t) (V t).1 (V t).2 hb hm hη
  simp only [Prod.mk.eta] at hv
  rw [hv] at hV
  have hV1 : HasDerivAt (fun s=>(V s).1) ((1-2*x t)*(V t).1*shootingG b H c η (m t)+X (x t)*(shootingGD b H c η (m t)*(V t).2-χ/(η*M (m t)*(b-m t)))) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hV
  have hV2 : HasDerivAt (fun s=>(V s).2) (shootingSlope b k (m t)*(V t).2-(V t).1-κ*shootingH b (m t)) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hV
  have hX : HasDerivAt X (1-2*x t) (x t) := by
    convert (hasDerivAt_id (x t)).mul ((hasDerivAt_id (x t)).const_sub 1) using 1
    · rfl
    · simp [id_eq]; ring
  have hX' := hX.comp t hxd
  have hX0 : X (x t)≠0 := by unfold X; exact (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  constructor
  · have hh := hV1.div hX' hX0
    convert hh using 1
    · rfl
    · simp only [Function.comp_apply]
      field_simp [hX0]
      ring
  · convert hV2 using 1
    field_simp [hX0]

theorem shooting_normalized_determinant (x m E : ℝ→ℝ) (V : ℝ→ℝ×ℝ) (t b H c k η κ χ : ℝ)
    (hb : 0<b ∧ b<1) (hm : 0<m t ∧ m t<b) (hη : 0<η) (hx : 0<x t ∧ x t<1)
    (hxd : HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : HasDerivAt m (shootingF b k (m t)-x t) t)
    (hE : HasDerivAt E (-E t*shootingSlope b k (m t)) t)
    (hV : HasDerivAt V ((fderiv ℝ (paramShooting b H c k η κ χ) (0,(x t,m t))) (1,V t)) t) :
    HasDerivAt (fun s=>E s*((shootingF b k (m s)-x s)*((V s).1/X (x s))-shootingG b H c η (m s)*(V s).2))
      (E t*(-χ*(shootingF b k (m t)-x t)/(η*M (m t)*(b-m t))+κ*shootingG b H c η (m t)*shootingH b (m t))) t := by
  obtain ⟨hu,hv⟩ := normalized_shooting_variation x m V t b H c k η κ χ hb hm hη hx hxd hV
  have hw := ((shootingF_derivative b k (m t) hm.2.ne).comp t hmd).sub hxd
  have hg := (shootingG_derivative_height b H c η (m t) hb hm hη).comp t hmd
  have h := planar_variation_determinant E (fun s=>shootingF b k (m s)-x s)
    (fun s=>shootingG b H c η (m s)) (fun s=>(V s).1/X (x s)) (fun s=>(V s).2) t
    (shootingSlope b k (m t)) (X (x t)) (shootingGD b H c η (m t))
    (-χ/(η*M (m t)*(b-m t))) (-κ*shootingH b (m t)) hE hw hg
    (by simpa only [sub_eq_add_neg,neg_div] using hu) (by simpa only [sub_eq_add_neg,neg_mul] using hv)
  convert h using 1
  ring

end
end ViramelisIV
#print axioms ViramelisIV.normalized_shooting_variation
#print axioms ViramelisIV.shooting_normalized_determinant
