module
public import ContinuousMapConstSmooth
public import JointSaddleC1Family

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

abbrev SaddleCoeffs := ℝ×ℝ×ℝ×ℝ×ℝ×ℝ

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

abbrev SaddleCMInputs (K : Type*) [TopologicalSpace K] := SaddleCoeffs×C(K,ℝ)

def saddleCMB (z : SaddleCMInputs K) : C(K,ℝ) := ContinuousMap.const K z.1.1
def saddleCMN (z : SaddleCMInputs K) : C(K,ℝ) := ContinuousMap.const K z.1.2.1
def saddleCMH (z : SaddleCMInputs K) : C(K,ℝ) := ContinuousMap.const K z.1.2.2.1
def saddleCMC (z : SaddleCMInputs K) : C(K,ℝ) := ContinuousMap.const K z.1.2.2.2.1
def saddleCME (z : SaddleCMInputs K) : C(K,ℝ) := ContinuousMap.const K z.1.2.2.2.2.1
def saddleCMA (z : SaddleCMInputs K) : C(K,ℝ) := ContinuousMap.const K z.1.2.2.2.2.2
def saddleCMM (u : C(K,ℝ)) (z : SaddleCMInputs K) : C(K,ℝ) := saddleCMN z-u*z.2
def saddleCMSecDen (u : C(K,ℝ)) (z : SaddleCMInputs K) : C(K,ℝ) :=
  (saddleCMB z-saddleCMN z)*(saddleCMB z-saddleCMM u z)
def saddleCMGDen (u : C(K,ℝ)) (z : SaddleCMInputs K) : C(K,ℝ) :=
  saddleCME z*saddleCMM u z*(1-saddleCMM u z)*(saddleCMB z-saddleCMM u z)
def saddleCMGNum (u : C(K,ℝ)) (z : SaddleCMInputs K) : C(K,ℝ) :=
  saddleCMH z-(1/2:ℝ) • (saddleCMM u z-saddleCMB z)^2-saddleCMC z
def saddleCMG (u : C(K,ℝ)) (z : SaddleCMInputs K) : C(K,ℝ) :=
  saddleCMGNum u z*Ring.inverse (saddleCMGDen u z)
def saddleCMFullDen (u : C(K,ℝ)) (z : SaddleCMInputs K) : C(K,ℝ) :=
  (1-u)*saddleCMG u z
def saddleCMLift (u : C(K,ℝ)) (z : SaddleCMInputs K) : C(K,ℝ) :=
  (1-saddleCMA z*Ring.inverse (saddleCMSecDen u z)*z.2)*Ring.inverse (saddleCMFullDen u z)-z.2

omit [CompactSpace K] in
theorem saddleCM_lift_eval (u : C(K,ℝ)) (z : SaddleCMInputs K)
    (hsec : ∀ t,saddleCMSecDen u z t≠0)
    (hg : ∀ t,saddleCMGDen u z t≠0)
    (hfull : ∀ t,saddleCMFullDen u z t≠0)
    (t : K) :
    saddleCMLift u z t=
      (1-z.1.2.2.2.2.2/((z.1.1-z.1.2.1)*(z.1.1-(z.1.2.1-u t*z.2 t)))*z.2 t)/
      ((1-u t)*shootingG z.1.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2.1 (z.1.2.1-u t*z.2 t))-z.2 t := by
  unfold saddleCMLift
  simp only [ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.one_apply]
  rw [continuous_map_inverse_apply _ hsec,continuous_map_inverse_apply _ hfull]
  unfold saddleCMFullDen saddleCMG
  simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply]
  rw [continuous_map_inverse_apply _ hg]
  unfold saddleCMGDen saddleCMGNum saddleCMSecDen saddleCMM saddleCMB saddleCMN saddleCMH saddleCMC saddleCME saddleCMA
  simp only [ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.one_apply,ContinuousMap.const_apply,
    ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul]
  unfold shootingG activeF M
  simp only [div_eq_mul_inv]
  ring

theorem saddleCM_lift_smooth (u : C(K,ℝ)) (z : SaddleCMInputs K)
    (hsec : ∀ t,saddleCMSecDen u z t≠0)
    (hg : ∀ t,saddleCMGDen u z t≠0)
    (hfull : ∀ t,saddleCMFullDen u z t≠0) :
    ContDiffAt ℝ (⊤:ℕ∞) (saddleCMLift u) z := by
  have hB : ContDiffAt ℝ (⊤:ℕ∞) saddleCMB z := continuous_map_const_lift_smooth _ _ (by fun_prop)
  have hN : ContDiffAt ℝ (⊤:ℕ∞) saddleCMN z := continuous_map_const_lift_smooth _ _ (by fun_prop)
  have hH : ContDiffAt ℝ (⊤:ℕ∞) saddleCMH z := continuous_map_const_lift_smooth _ _ (by fun_prop)
  have hC : ContDiffAt ℝ (⊤:ℕ∞) saddleCMC z := continuous_map_const_lift_smooth _ _ (by fun_prop)
  have hE : ContDiffAt ℝ (⊤:ℕ∞) saddleCME z := continuous_map_const_lift_smooth _ _ (by fun_prop)
  have hA : ContDiffAt ℝ (⊤:ℕ∞) saddleCMA z := continuous_map_const_lift_smooth _ _ (by fun_prop)
  have hY : ContDiffAt ℝ (⊤:ℕ∞) (fun v:SaddleCMInputs K=>v.2) z := by fun_prop
  have hM : ContDiffAt ℝ (⊤:ℕ∞) (saddleCMM u) z := by unfold saddleCMM; exact hN.sub (contDiffAt_const.mul hY)
  have hsecD : ContDiffAt ℝ (⊤:ℕ∞) (saddleCMSecDen u) z := by
    unfold saddleCMSecDen
    exact (hB.sub hN).mul (hB.sub hM)
  have hGDen : ContDiffAt ℝ (⊤:ℕ∞) (saddleCMGDen u) z := by
    unfold saddleCMGDen
    exact ((hE.mul hM).mul (contDiffAt_const.sub hM)).mul (hB.sub hM)
  have hGNum : ContDiffAt ℝ (⊤:ℕ∞) (saddleCMGNum u) z := by
    unfold saddleCMGNum
    exact (hH.sub ((hM.sub hB).pow 2 |>.const_smul (1/2:ℝ))).sub hC
  have hG : ContDiffAt ℝ (⊤:ℕ∞) (saddleCMG u) z := by
    unfold saddleCMG
    exact hGNum.mul (continuous_map_rational_inverse_smooth _ _ hGDen hg)
  have hD : ContDiffAt ℝ (⊤:ℕ∞) (saddleCMFullDen u) z := by
    unfold saddleCMFullDen
    exact contDiffAt_const.mul hG
  have hSecInv := continuous_map_rational_inverse_smooth _ _ hsecD hsec
  have hDInv := continuous_map_rational_inverse_smooth _ _ hD hfull
  unfold saddleCMLift
  exact ((contDiffAt_const.sub ((hA.mul hSecInv).mul hY)).mul hDInv).sub hY

end
end ViramelisIV
#print axioms ViramelisIV.saddleCM_lift_eval
#print axioms ViramelisIV.saddleCM_lift_smooth
