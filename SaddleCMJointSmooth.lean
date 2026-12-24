module
public import PhysicalSaddleCMSmooth

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 800000

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem saddleCM_lift_joint_smooth (u : C(K,ℝ)) (z : SaddleCMInputs K)
    (hsec : ∀ t,saddleCMSecDen u z t≠0)
    (hg : ∀ t,saddleCMGDen u z t≠0)
    (hfull : ∀ t,saddleCMFullDen u z t≠0) :
    ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>saddleCMLift w.1 w.2) (u,z) := by
  let w0: C(K,ℝ)×SaddleCMInputs K := (u,z)
  have hB : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>saddleCMB w.2) w0 :=
    continuous_map_const_lift_smooth (fun v:C(K,ℝ)×SaddleCMInputs K=>v.2.1.1) w0 (by fun_prop)
  have hN : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>saddleCMN w.2) w0 :=
    continuous_map_const_lift_smooth (fun v:C(K,ℝ)×SaddleCMInputs K=>v.2.1.2.1) w0 (by fun_prop)
  have hH : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>saddleCMH w.2) w0 :=
    continuous_map_const_lift_smooth (fun v:C(K,ℝ)×SaddleCMInputs K=>v.2.1.2.2.1) w0 (by fun_prop)
  have hC : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>saddleCMC w.2) w0 :=
    continuous_map_const_lift_smooth (fun v:C(K,ℝ)×SaddleCMInputs K=>v.2.1.2.2.2.1) w0 (by fun_prop)
  have hE : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>saddleCME w.2) w0 :=
    continuous_map_const_lift_smooth (fun v:C(K,ℝ)×SaddleCMInputs K=>v.2.1.2.2.2.2.1) w0 (by fun_prop)
  have hA : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>saddleCMA w.2) w0 :=
    continuous_map_const_lift_smooth (fun v:C(K,ℝ)×SaddleCMInputs K=>v.2.1.2.2.2.2.2) w0 (by fun_prop)
  have hY : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>w.2.2) w0 := by fun_prop
  have hU : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>w.1) w0 := by fun_prop
  have hM : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>saddleCMM w.1 w.2) w0 := by
    unfold saddleCMM
    exact hN.sub (hU.mul hY)
  have hsecD : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>saddleCMSecDen w.1 w.2) w0 := by
    unfold saddleCMSecDen
    exact (hB.sub hN).mul (hB.sub hM)
  have hGDen : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>saddleCMGDen w.1 w.2) w0 := by
    unfold saddleCMGDen
    exact ((hE.mul hM).mul (contDiffAt_const.sub hM)).mul (hB.sub hM)
  have hGNum : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>saddleCMGNum w.1 w.2) w0 := by
    unfold saddleCMGNum
    exact (hH.sub ((hM.sub hB).pow 2 |>.const_smul (1/2:ℝ))).sub hC
  have hG : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>saddleCMG w.1 w.2) w0 := by
    unfold saddleCMG
    exact hGNum.mul (continuous_map_rational_inverse_smooth _ _ hGDen hg)
  have hD : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×SaddleCMInputs K=>saddleCMFullDen w.1 w.2) w0 := by
    unfold saddleCMFullDen
    exact (contDiffAt_const.sub hU).mul hG
  have hSecInv := continuous_map_rational_inverse_smooth _ _ hsecD hsec
  have hDInv := continuous_map_rational_inverse_smooth _ _ hD hfull
  unfold saddleCMLift
  exact ((contDiffAt_const.sub ((hA.mul hSecInv).mul hY)).mul hDInv).sub hY

theorem physical_saddle_cm_joint_smooth (u : C(K,ℝ)) (z : ShootingFullParams×C(K,ℝ))
    (hk : z.1.2.2.2≠1) (hb : center z.1.1≠0)
    (hsec : ∀ t,saddleCMSecDen u (physicalSaddleCoeffs z.1,z.2) t≠0)
    (hg : ∀ t,saddleCMGDen u (physicalSaddleCoeffs z.1,z.2) t≠0)
    (hfull : ∀ t,saddleCMFullDen u (physicalSaddleCoeffs z.1,z.2) t≠0) :
    ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×(ShootingFullParams×C(K,ℝ))=>physicalSaddleCMLift w.1 w.2) (u,z) := by
  have hp := (physical_saddle_coeffs_smooth z.1 hk hb).comp (u,z) (show ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×(ShootingFullParams×C(K,ℝ))=>w.2.1) (u,z) by fun_prop)
  have hY : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×(ShootingFullParams×C(K,ℝ))=>w.2.2) (u,z) := by fun_prop
  have hU : ContDiffAt ℝ (⊤:ℕ∞) (fun w:C(K,ℝ)×(ShootingFullParams×C(K,ℝ))=>w.1) (u,z) := by fun_prop
  exact (saddleCM_lift_joint_smooth u (physicalSaddleCoeffs z.1,z.2) hsec hg hfull).comp (u,z) (hU.prodMk (hp.prodMk hY))

end
end ViramelisIV
#print axioms ViramelisIV.saddleCM_lift_joint_smooth
#print axioms ViramelisIV.physical_saddle_cm_joint_smooth
