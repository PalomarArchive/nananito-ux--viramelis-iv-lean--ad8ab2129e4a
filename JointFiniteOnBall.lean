module
public import JointFiniteDifferentiable

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_finite_variations_on_ball (F : ShootingFullParams×(ℝ×ℝ)→(ℝ×ℝ)) (p0 : ShootingFullParams)
    (Y : ShootingFullParams→ℝ→(ℝ×ℝ)) (S : Set (ℝ×ℝ)) (ρ T L : ℝ)
    (hS : IsCompact S) (hcv : Convex ℝ S) (hT : 0<T) (hL : 0≤L)
    (hCD : ∀ z∈closedBall p0 ρ ×ˢ S,ContDiffAt ℝ 1 F z)
    (hY : ∀ q∈closedBall p0 ρ,∀ t∈Icc 0 T,Y q t∈S ∧ HasDerivAt (Y q) (F (q,Y q t)) t)
    (hLip : ∀ q∈closedBall p0 ρ,∀ v∈closedBall p0 ρ,∀ t∈Icc 0 T,‖Y q t-Y v t‖≤L*dist q v)
    (h0 : ∀ p∈ball p0 ρ,DifferentiableAt ℝ (fun p=>Y p 0) p) :
    (∀ p∈ball p0 ρ,∀ t∈Icc 0 T,DifferentiableAt ℝ (fun p=>Y p t) p) ∧
    ∀ p∈ball p0 ρ,∀ h,∃ V : ℝ→(ℝ×ℝ),
      V 0=(fderiv ℝ (fun p=>Y p 0) p) h ∧ ContinuousOn V (Icc 0 T) ∧
      (∀ t∈Icc 0 T,V t=(fderiv ℝ (fun p=>Y p t) p) h) ∧
      ∀ t∈Ioo 0 T,HasDerivAt V ((fderiv ℝ F (p,Y p t)) (h,V t)) t := by
  have hr (p : ShootingFullParams) (hp : p∈ball p0 ρ) : ∃ r>0,closedBall p r⊆closedBall p0 ρ := by
    obtain ⟨r,hr,hc,_⟩:=joint_parameter_box_recenter p0 p ρ 0 0 0 hp
    exact ⟨r,hr,hc⟩
  have hdiff : ∀ p∈ball p0 ρ,∀ t∈Icc 0 T,DifferentiableAt ℝ (fun p=>Y p t) p := by
    intro p hp t ht
    obtain ⟨r,hr,hc⟩:=hr p hp
    exact joint_finite_family_differentiable F p Y S r T L hS hcv hr hT hL
      (fun z hz=>hCD z ⟨hc hz.1,hz.2⟩) (fun q hq=>hY q (hc hq))
      (fun q hq v hv=>hLip q (hc hq) v (hc hv)) (h0 p hp) t ht
  refine ⟨hdiff,?_⟩
  intro p hp h
  obtain ⟨r,hr,hc⟩:=hr p hp
  have hpr : p∈closedBall p r := mem_closedBall_self hr.le
  let L0:=fderiv ℝ (fun p=>Y p 0) p
  have hline : HasDerivAt (fun z:ℝ=>p+z • h) h 0 := by
    convert ((hasDerivAt_id (0:ℝ)).smul_const h).const_add p using 1 <;> simp [id_eq]
  have hF : HasFDerivAt (fun p=>Y p 0) L0 (p+(0:ℝ) • h) := by
    simpa only [zero_smul,add_zero] using (h0 p hp).hasFDerivAt
  have hv0:=hF.comp_hasDerivAt 0 hline
  obtain ⟨V,hV0,hVc,hVp,hVd⟩:=joint_finite_directional_variation F p h Y S r T L (L0 h)
    hS hcv hr hT hL (fun z hz=>hCD z ⟨hc hz.1,hz.2⟩) (fun q hq=>hY q (hc hq))
    (fun q hq t ht=>hLip q (hc hq) p (hc hpr) t ht) hv0
  refine ⟨V,hV0,hVc,?_,hVd⟩
  intro t ht
  have hf : HasFDerivAt (fun p=>Y p t) (fderiv ℝ (fun p=>Y p t) p) (p+(0:ℝ) • h) := by
    simpa only [zero_smul,add_zero] using (hdiff p hp t ht).hasFDerivAt
  have hh:=hf.comp_hasDerivAt 0 hline
  exact (hVp t ht).unique hh

end
end ViramelisIV
#print axioms ViramelisIV.joint_finite_variations_on_ball
