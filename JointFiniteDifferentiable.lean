module
public import JointFiniteDirectional
public import FiniteLinearFamilyFast
public import VectorLineFrechet

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_finite_field_fderiv_bound (F : ShootingFullParams×(ℝ×ℝ)→(ℝ×ℝ)) (p : ShootingFullParams)
    (ρ : ℝ) (S : Set (ℝ×ℝ)) (hS : IsCompact S)
    (hCD : ∀ z∈closedBall p ρ ×ˢ S,ContDiffAt ℝ 1 F z) :
    ∃ B≥0,∀ z∈closedBall p ρ ×ˢ S,‖fderiv ℝ F z‖≤B := by
  let C:=closedBall p ρ ×ˢ S
  have hc : IsCompact C := (isCompact_closedBall _ _).prod hS
  have hC : ContinuousOn (fun z=>‖fderiv ℝ F z‖) C := fun z hz=>((hCD z hz).continuousAt_fderiv (by norm_num)).norm.continuousWithinAt
  obtain ⟨B,hB⟩:=(hc.image_of_continuousOn hC).bddAbove
  exact ⟨max B 0,le_max_right _ _,fun z hz=>le_trans (hB ⟨z,hz,rfl⟩) (le_max_left _ _)⟩

theorem joint_finite_family_differentiable (F : ShootingFullParams×(ℝ×ℝ)→(ℝ×ℝ)) (p : ShootingFullParams)
    (Y : ShootingFullParams→ℝ→(ℝ×ℝ)) (S : Set (ℝ×ℝ)) (ρ T L : ℝ)
    (hS : IsCompact S) (hcv : Convex ℝ S) (hρ : 0<ρ) (hT : 0<T) (hL : 0≤L)
    (hCD : ∀ z∈closedBall p ρ ×ˢ S,ContDiffAt ℝ 1 F z)
    (hY : ∀ q∈closedBall p ρ,∀ t∈Icc 0 T,Y q t∈S ∧ HasDerivAt (Y q) (F (q,Y q t)) t)
    (hLip : ∀ q∈closedBall p ρ,∀ v∈closedBall p ρ,∀ t∈Icc 0 T,‖Y q t-Y v t‖≤L*dist q v)
    (h0 : DifferentiableAt ℝ (fun p=>Y p 0) p) :
    ∀ t∈Icc 0 T,DifferentiableAt ℝ (fun p=>Y p t) p := by
  let L0:=fderiv ℝ (fun p=>Y p 0) p
  let J:=fun t=>fderiv ℝ F (p,Y p t)
  let A:=fun t=>if t∈Icc 0 T then (J t).comp (ContinuousLinearMap.inr ℝ ShootingFullParams (ℝ×ℝ)) else 0
  let D:=fun t=>(J t).comp (ContinuousLinearMap.inl ℝ ShootingFullParams (ℝ×ℝ))
  have hp : p∈closedBall p ρ := mem_closedBall_self hρ.le
  obtain ⟨B,hB,hJ⟩:=joint_finite_field_fderiv_bound F p ρ S hS hCD
  let K : NNReal:=⟨B,hB⟩
  have hA : ∀ t,‖A t‖≤(K:ℝ) := by
    intro t
    by_cases ht : t∈Icc 0 T
    · simp only [A,ite_eq_left ht]
      apply ContinuousLinearMap.opNorm_le_bound _ hB
      intro x
      have hh := (J t).le_opNorm ((0:ShootingFullParams),x)
      have hn : ‖((0:ShootingFullParams),x)‖=‖x‖ := by simp [Prod.norm_def]
      rw [hn] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (hJ (p,Y p t) ⟨hp,(hY p hp t ht).1⟩) (norm_nonneg _))
    · simp only [A,ite_eq_right ht,norm_zero]; exact K.coe_nonneg
  have hdir (h : ShootingFullParams) : ∃ V : ℝ→(ℝ×ℝ),V 0=L0 h ∧ ContinuousOn V (Icc 0 T) ∧
      (∀ t∈Icc 0 T,HasDerivAt (fun z:ℝ=>Y (p+z • h) t) (V t) 0) ∧
      ∀ t∈Ioo 0 T,HasDerivAt V (A t (V t)+D t h) t := by
    have hh : HasDerivAt (fun z:ℝ=>p+z • h) h 0 := by
      convert ((hasDerivAt_id (0:ℝ)).smul_const h).const_add p using 1 <;> simp [id_eq]
    have hF : HasFDerivAt (fun p=>Y p 0) L0 (p+(0:ℝ) • h) := by
      simpa only [zero_smul,add_zero] using h0.hasFDerivAt
    have hv0:=hF.comp_hasDerivAt 0 hh
    obtain ⟨V,hV0,hVc,hVp,hVd⟩:=joint_finite_directional_variation F p h Y S ρ T L (L0 h)
      hS hcv hρ hT hL hCD hY (fun q hq t ht=>hLip q hq p hp t ht) hv0
    refine ⟨V,hV0,hVc,hVp,?_⟩
    intro t ht
    have he : A t (V t)+D t h=J t (h,V t) := by
      simp only [A,ite_eq_left (Ioo_subset_Icc_self ht),D,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,ContinuousLinearMap.inl_apply]
      rw [←map_add]
      congr 1
      ext <;> simp
    rw [he]
    exact hVd t ht
  choose V hV0 hVc hVp hVd using hdir
  intro t ht
  obtain ⟨M,hM⟩:=finite_linear_family_clm A D L0 V T K hT hA hV0 hVc hVd t ht
  have hder := finite_dimensional_lipschitz_vector_line_to_fderiv (fun p=>Y p t) p M ρ L hρ hL
    (fun q hq v hv=>hLip q hq v hv t ht) (fun h=>by rw [hM h]; exact hVp h t ht)
  exact hder.differentiableAt

end
end ViramelisIV
#print axioms ViramelisIV.joint_finite_field_fderiv_bound
#print axioms ViramelisIV.joint_finite_family_differentiable
