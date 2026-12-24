module
public import FiniteUnitPrimitiveODE
public import ShootingPathSegment

@[expose] public section


open Set Filter MeasureTheory Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem finite_segment_primitive (W F:C(SmoothUnitInterval,ℝ)) (y:ℝ→ℝ) (s D:ℝ)
    (hy:∀ v:SmoothUnitInterval,W v=y (s+D*v.val))
    (hder:∀ v:SmoothUnitInterval,HasDerivAt y (F v) (s+D*v.val)) :
    W=ContinuousMap.const SmoothUnitInterval (y s)+D • unitPrimitiveCLM F := by
  let z:=fun v:ℝ=>y (s+D*v)
  have hz0 : z 0=y s := by unfold z; simp
  have hd (v:ℝ) (hv:v∈Ioo (0:ℝ) 1) : HasDerivAt z ((D • F : C(SmoothUnitInterval,ℝ)) ⟨v,Ioo_subset_Icc_self hv⟩) v := by
    let V:SmoothUnitInterval:=⟨v,Ioo_subset_Icc_self hv⟩
    have hlin : HasDerivAt (fun t:ℝ=>s+D*t) D v := by
      convert ((hasDerivAt_id v).const_mul D).const_add s using 1
      · funext t; rfl
      · rw [mul_one]
    have hh := (hder V).comp v hlin
    change HasDerivAt z (D*F V) v
    convert hh using 1
    · funext t; rfl
    · exact mul_comm D (F V)
  have hh:=finite_unit_primitive_ode W (D • F) z (fun t ht=>hy ⟨t,ht⟩) hd
  rw [map_smul,hz0] at hh
  exact hh

theorem shooting_picard_segment_fixed (p0:ShootingFullParams) (ρ T s D A N:ℝ)
    (Y:ShootingFullParams→ℝ→(ℝ×ℝ))
    (hseg:∀ v∈Icc (0:ℝ) 1,s+D*v∈Icc 0 T)
    (hC:∀ p∈closedBall p0 ρ,ContinuousOn (Y p) (Icc 0 T))
    (p:ShootingFullParams) (hp:p∈closedBall p0 ρ)
    (hA:0<A) (hN:N<center p.1) (hb:center p.1<1) (hη:0<p.2.2.1)
    (hY:∀ t∈Icc 0 T,Y p t∈Icc (0:ℝ) 1 ×ˢ Icc A N ∧ HasDerivAt (Y p) (jointFullShootingField (p,Y p t)) t) :
    shootingPicardMap (fun q=>Y q s) D (p,shotPathSegment p0 ρ T s D Y hseg hC p)=shotPathSegment p0 ρ T s D Y hseg hC p := by
  let W:=shotPathSegment p0 ρ T s D Y hseg hC p
  let F:=shotCMLift (p,W)
  have hWeval (v:SmoothUnitInterval) : (W.1 v,W.2 v)=Y p (s+D*v.val) :=
    shot_path_segment_eval p0 ρ T s D Y hseg hC p hp v
  have hWbox : W∈shootingPathBox A N := by
    intro v
    rw [hWeval]
    exact (hY _ (hseg v v.2)).1
  obtain ⟨hm,hg⟩:=shot_cm_denominators_on_box p W A N hA hN hb hη hWbox
  have hFeval (v:SmoothUnitInterval) : (F.1 v,F.2 v)=jointFullShootingField (p,Y p (s+D*v.val)) := by
    rw [←hWeval]
    exact shot_cm_lift_eval (p,W) hm hg v
  have hx:=finite_segment_primitive W.1 F.1 (fun t=>(Y p t).1) s D
    (fun v=>congrArg Prod.fst (hWeval v)) (by
      intro v
      have hh := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (s+D*v.val) ((hY _ (hseg v v.2)).2)
      change HasDerivAt (fun t=>(Y p t).1) (jointFullShootingField (p,Y p (s+D*v.val))).1 (s+D*v.val) at hh
      rw [←congrArg Prod.fst (hFeval v)] at hh
      exact hh)
  have hy:=finite_segment_primitive W.2 F.2 (fun t=>(Y p t).2) s D
    (fun v=>congrArg Prod.snd (hWeval v)) (by
      intro v
      have hh := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (s+D*v.val) ((hY _ (hseg v v.2)).2)
      change HasDerivAt (fun t=>(Y p t).2) (jointFullShootingField (p,Y p (s+D*v.val))).2 (s+D*v.val) at hh
      rw [←congrArg Prod.snd (hFeval v)] at hh
      exact hh)
  exact Prod.ext hx.symm hy.symm

end
end ViramelisIV
#print axioms ViramelisIV.finite_segment_primitive
#print axioms ViramelisIV.shooting_picard_segment_fixed
