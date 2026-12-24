module
public import JointFiniteDirectional
public import ClampedODE

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

def jointFullShootingField (z : ShootingFullParams×(ℝ×ℝ)) : ℝ×ℝ :=
  shootingVector (center z.1.1) (height z.1.1) z.1.2.1 z.1.2.2.2 z.1.2.2.1 z.2

def jointFullShootingInitial (p : ShootingFullParams) : ℝ×ℝ :=
  (shootingF (center p.1) p.2.2.2 (leftThreshold p.1),leftThreshold p.1)

theorem joint_full_shooting_field_smooth (z0 : ShootingFullParams×(ℝ×ℝ))
    (hb : 0<center z0.1.1 ∧ center z0.1.1<1)
    (hη : 0<z0.1.2.2.1) (hm : 0<z0.2.2 ∧ z0.2.2<center z0.1.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) jointFullShootingField z0 := by
  let b:=fun z:ShootingFullParams×(ℝ×ℝ)=>center z.1.1
  let H:=fun z:ShootingFullParams×(ℝ×ℝ)=>height z.1.1
  let c:=fun z:ShootingFullParams×(ℝ×ℝ)=>z.1.2.1
  let k:=fun z:ShootingFullParams×(ℝ×ℝ)=>z.1.2.2.2
  let η:=fun z:ShootingFullParams×(ℝ×ℝ)=>z.1.2.2.1
  let x:=fun z:ShootingFullParams×(ℝ×ℝ)=>z.2.1
  let m:=fun z:ShootingFullParams×(ℝ×ℝ)=>z.2.2
  have hb' : ContDiffAt ℝ (⊤ : ℕ∞) b z0 := by unfold b center; fun_prop
  have hH : ContDiffAt ℝ (⊤ : ℕ∞) H z0 := by unfold H height; fun_prop
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) c z0 := by unfold c; fun_prop
  have hk : ContDiffAt ℝ (⊤ : ℕ∞) k z0 := by unfold k; fun_prop
  have hη' : ContDiffAt ℝ (⊤ : ℕ∞) η z0 := by unfold η; fun_prop
  have hm' : ContDiffAt ℝ (⊤ : ℕ∞) m z0 := by unfold m; fun_prop
  have hx : ContDiffAt ℝ (⊤ : ℕ∞) x z0 := by unfold x; fun_prop
  have hX : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>X (x z)) z0 := by unfold X; fun_prop
  have hGnum : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>activeF (b z) (H z) (c z) (m z)) z0 := by unfold activeF; fun_prop
  have hGden : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>η z*M (m z)*(b z-m z)) z0 := by unfold M; fun_prop
  have hGden0 : η z0*M (m z0)*(b z0-m z0)≠0 := by unfold η M m b; exact (mul_pos (mul_pos hη (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb.2)))) (sub_pos.mpr hm.2)).ne'
  have hG := hGnum.div hGden hGden0
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>1/(2*b z)) z0 := contDiffAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) hb.1.ne')
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>m z/(b z-m z)) z0 := hm'.div (hb'.sub hm') (sub_ne_zero.mpr hm.2.ne')
  exact (hX.mul hG).prodMk ((h1.add ((h1.sub hk).mul h2)).sub hx)

theorem joint_full_shooting_initial_smooth (p : ShootingFullParams)
    (hb : 0<center p.1) (ha : leftThreshold p.1<center p.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) jointFullShootingInitial p := by
  let b:=fun p:ShootingFullParams=>center p.1
  let a:=fun p:ShootingFullParams=>leftThreshold p.1
  let k:=fun p:ShootingFullParams=>p.2.2.2
  have hb' : ContDiffAt ℝ (⊤ : ℕ∞) b p := by unfold b center; fun_prop
  have ha' : ContDiffAt ℝ (⊤ : ℕ∞) a p := by unfold a leftThreshold; fun_prop
  have hk : ContDiffAt ℝ (⊤ : ℕ∞) k p := by unfold k; fun_prop
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>1/(2*b z)) p := contDiffAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) hb.ne')
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>a z/(b z-a z)) p := ha'.div (hb'.sub ha') (sub_ne_zero.mpr ha.ne')
  exact (h1.add ((h1.sub hk).mul h2)).prodMk ha'

end
end ViramelisIV
#print axioms ViramelisIV.joint_full_shooting_field_smooth
#print axioms ViramelisIV.joint_full_shooting_initial_smooth
