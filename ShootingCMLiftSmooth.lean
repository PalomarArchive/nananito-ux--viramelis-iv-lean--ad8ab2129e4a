module
public import ContinuousMapConstSmooth
public import JointFullShootingField

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 1000000

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
abbrev ShootingCMInputs (K : Type*) [TopologicalSpace K] := ShootingFullParams×(C(K,ℝ)×C(K,ℝ))

def shotCMB (z:ShootingCMInputs K) : C(K,ℝ) := ContinuousMap.const K (center z.1.1)
def shotCMH (z:ShootingCMInputs K) : C(K,ℝ) := ContinuousMap.const K (height z.1.1)
def shotCMC (z:ShootingCMInputs K) : C(K,ℝ) := ContinuousMap.const K z.1.2.1
def shotCMK (z:ShootingCMInputs K) : C(K,ℝ) := ContinuousMap.const K z.1.2.2.2
def shotCME (z:ShootingCMInputs K) : C(K,ℝ) := ContinuousMap.const K z.1.2.2.1
def shotCMK0 (z:ShootingCMInputs K) : C(K,ℝ) := ContinuousMap.const K (shootingK0 (center z.1.1))
def shotCMMden (z:ShootingCMInputs K) : C(K,ℝ) := shotCMB z-z.2.2
def shotCMGden (z:ShootingCMInputs K) : C(K,ℝ) := shotCME z*z.2.2*(1-z.2.2)*shotCMMden z
def shotCMGnum (z:ShootingCMInputs K) : C(K,ℝ) := shotCMH z-(1/2:ℝ) • (z.2.2-shotCMB z)^2-shotCMC z
def shotCMLift (z:ShootingCMInputs K) : C(K,ℝ)×C(K,ℝ) :=
  (z.2.1*(1-z.2.1)*(shotCMGnum z*Ring.inverse (shotCMGden z)),
    shotCMK0 z+(shotCMK0 z-shotCMK z)*(z.2.2*Ring.inverse (shotCMMden z))-z.2.1)

omit [CompactSpace K] in
theorem shot_cm_lift_eval (z:ShootingCMInputs K)
    (hm : ∀ t,shotCMMden z t≠0) (hg : ∀ t,shotCMGden z t≠0) (t:K) :
    ((shotCMLift z).1 t,(shotCMLift z).2 t)=jointFullShootingField (z.1,(z.2.1 t,z.2.2 t)) := by
  unfold shotCMLift
  simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.one_apply]
  rw [continuous_map_inverse_apply _ hg,continuous_map_inverse_apply _ hm]
  unfold shotCMGnum shotCMGden shotCMMden shotCMB shotCMH shotCMC shotCMK shotCME shotCMK0
  simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,ContinuousMap.const_apply,
    ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul]
  unfold jointFullShootingField shootingVector shootingG shootingF shootingH activeF X M shootingK0
  congr 1
  simp only [div_eq_mul_inv]
  ring

theorem shot_cm_lift_smooth (z:ShootingCMInputs K) (hb : center z.1.1≠0)
    (hm : ∀ t,shotCMMden z t≠0) (hg : ∀ t,shotCMGden z t≠0) :
    ContDiffAt ℝ (⊤:ℕ∞) shotCMLift z := by
  have hb' : ContDiffAt ℝ (⊤:ℕ∞) (fun v:ShootingCMInputs K=>center v.1.1) z := by unfold center; fun_prop
  have hB : ContDiffAt ℝ (⊤:ℕ∞) shotCMB z := continuous_map_const_lift_smooth _ _ hb'
  have hH : ContDiffAt ℝ (⊤:ℕ∞) shotCMH z := continuous_map_const_lift_smooth _ _ (by unfold height; fun_prop)
  have hC : ContDiffAt ℝ (⊤:ℕ∞) shotCMC z := continuous_map_const_lift_smooth _ _ (by fun_prop)
  have hK : ContDiffAt ℝ (⊤:ℕ∞) shotCMK z := continuous_map_const_lift_smooth _ _ (by fun_prop)
  have hE : ContDiffAt ℝ (⊤:ℕ∞) shotCME z := continuous_map_const_lift_smooth _ _ (by fun_prop)
  have hK0 : ContDiffAt ℝ (⊤:ℕ∞) shotCMK0 z := by
    apply continuous_map_const_lift_smooth
    unfold shootingK0
    exact contDiffAt_const.div (contDiffAt_const.mul hb') (mul_ne_zero (by norm_num) hb)
  have hX : ContDiffAt ℝ (⊤:ℕ∞) (fun v:ShootingCMInputs K=>v.2.1) z := by fun_prop
  have hM : ContDiffAt ℝ (⊤:ℕ∞) (fun v:ShootingCMInputs K=>v.2.2) z := by fun_prop
  have hMden : ContDiffAt ℝ (⊤:ℕ∞) shotCMMden z := hB.sub hM
  have hGden : ContDiffAt ℝ (⊤:ℕ∞) shotCMGden z := ((hE.mul hM).mul (contDiffAt_const.sub hM)).mul hMden
  have hGnum : ContDiffAt ℝ (⊤:ℕ∞) shotCMGnum z := (hH.sub ((hM.sub hB).pow 2 |>.const_smul (1/2:ℝ))).sub hC
  have hMinv := continuous_map_rational_inverse_smooth _ _ hMden hm
  have hGinv := continuous_map_rational_inverse_smooth _ _ hGden hg
  exact ((hX.mul (contDiffAt_const.sub hX)).mul (hGnum.mul hGinv)).prodMk
    ((hK0.add ((hK0.sub hK).mul (hM.mul hMinv))).sub hX)

end
end ViramelisIV
#print axioms ViramelisIV.shot_cm_lift_eval
#print axioms ViramelisIV.shot_cm_lift_smooth
