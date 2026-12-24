module
public import ACFilippovDependence

@[expose] public section


open Set Filter MeasureTheory
namespace ViramelisIV
noncomputable section

theorem right_bounded_derivative_lipschitz_on (f v : ℝ→ℝ) (s : ℝ) (C : NNReal)
    (hc : Continuous f) (hd : ∀ t≥s,HasDerivWithinAt f (v t) (Ioi t) t)
    (hv : ∀ t≥s,|v t|≤C) : LipschitzOnWith C f (Ici s) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total x y with h|h
  · rw [dist_comm (f x),dist_comm x,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact right_deriv_abs_bound f v x y C h hc.continuousOn (fun t ht=>hd t (le_trans hx ht.1.le)) (fun t ht=>hv t (le_trans hx ht.1.le))
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact right_deriv_abs_bound f v y x C h hc.continuousOn (fun t ht=>hd t (le_trans hy ht.1.le)) (fun t ht=>hv t (le_trans hy ht.1.le))

theorem right_filippov_is_ac (a b c k η s : ℝ) (x m B : ℝ→ℝ)
    (ha : 0<a) (hb : 0<b ∧ b<1) (hη : 0<η)
    (hsol : interiorFilippovAfter a b c k η s x m B) :
    interiorACFilippovAfter a b c k η s x m B := by
  obtain ⟨hcx,hcm,hstate,hxd,hmd,hB⟩:=hsol
  let Cx : NNReal := ⟨1+|c|,by positivity⟩
  let Cm : NNReal := ⟨η*(2+|k|),by positivity⟩
  have hvel (t : ℝ) (ht : s≤t) := interior_filippov_speed a b c k η (x t) (m t) (B t) ha hb hη (hstate t ht).1 (hstate t ht).2 (hB t ht)
  have hLipx := right_bounded_derivative_lipschitz_on x _ s Cx hcx hxd (fun t ht=>(hvel t ht).1)
  have hLipm := right_bounded_derivative_lipschitz_on m _ s Cm hcm hmd (fun t ht=>(hvel t ht).2)
  refine ⟨hstate,?_⟩
  intro T hT
  have hsub : uIcc s T ⊆ Ici s := by rw [uIcc_of_le hT]; exact fun t ht=>ht.1
  have hacx := (hLipx.mono hsub).absolutelyContinuousOnInterval
  have hacm := (hLipm.mono hsub).absolutelyContinuousOnInterval
  refine ⟨hacx,hacm,?_⟩
  filter_upwards [hacx.ae_differentiableAt,hacm.ae_differentiableAt] with t ht ht'
  intro hts
  have hu : t∈uIcc s T := by rwa [uIcc_of_le hT]
  have hxD := (ht hu).hasDerivAt
  have hmD := (ht' hu).hasDerivAt
  have hux : UniqueDiffWithinAt ℝ (Ioi t) t := uniqueDiffWithinAt_Ioi t
  have hxEq := ((hxd t hts.1).derivWithin hux).symm.trans (hxD.hasDerivWithinAt.derivWithin hux)
  have hmEq := ((hmd t hts.1).derivWithin hux).symm.trans (hmD.hasDerivWithinAt.derivWithin hux)
  rw [←hxEq] at hxD
  rw [←hmEq] at hmD
  exact ⟨hxD,hmD,hB t hts.1⟩

theorem ac_matches_right_filippov (a b c k η s : ℝ) (x m B y n C : ℝ→ℝ)
    (ha : 0<a) (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hsol' : interiorFilippovAfter a b c k η s y n C)
    (hx : x s=y s) (hm : m s=n s) :
    ∀ t≥s,x t=y t ∧ m t=n t :=
  ac_filippov_global_uniqueness a b c k η s x m B y n C ha.le hab hb hη hsol
    (right_filippov_is_ac a b c k η s y n C ha hb hη hsol') hx hm

end
end ViramelisIV
#print axioms ViramelisIV.right_bounded_derivative_lipschitz_on
#print axioms ViramelisIV.right_filippov_is_ac
#print axioms ViramelisIV.ac_matches_right_filippov
