module
public import JointAncientProductC1
public import JointFullPhysicalC1
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

def jointFullSeparation (Y : ShootingFullParams→ℝ→ℝ) (Z : ShootingFullParams→(ℝ×ℝ)) (ε : ℝ)
    (p : ShootingFullParams) : ℝ :=
  shootingN (leftThreshold p.1) p.2.2.2-(1-(Z p).1)*Y p (Real.log ((1-(Z p).1)/ε))-(Z p).2

theorem joint_full_separation_C1 (Y : ShootingFullParams→ℝ→ℝ) (Z : ShootingFullParams→(ℝ×ℝ)) (ε : ℝ)
    (p0 p : ShootingFullParams) (ρ : ℝ)
    (hp : p∈ball p0 ρ) (hε : 0<ε) (hu : 0<1-(Z p).1 ∧ 1-(Z p).1<ε)
    (hk : p.2.2.2≠1)
    (hY : ContDiffOn ℝ 1 (fun z:ShootingFullParams×ℝ=>Y z.1 z.2) (ball p0 ρ ×ˢ Iio (0:ℝ)))
    (hZ : ContDiffAt ℝ 1 Z p) :
    ContDiffAt ℝ 1 (jointFullSeparation Y Z ε) p := by
  let u:=fun p=>1-(Z p).1
  let σ:=fun p=>Real.log (u p/ε)
  have hσ0 : σ p<0 := Real.log_neg (div_pos hu.1 hε) ((div_lt_iff₀ hε).mpr (by simpa using hu.2))
  have hu' : ContDiffAt ℝ 1 u p := contDiffAt_const.sub hZ.fst
  have hσ : ContDiffAt ℝ 1 σ p := (hu'.div_const ε).log (div_ne_zero hu.1.ne' hε.ne')
  have hj : ContDiffAt ℝ 1 (fun p:ShootingFullParams=>(p,σ p)) p := contDiffAt_id.prodMk hσ
  have hy : ContDiffAt ℝ 1 (fun z:ShootingFullParams×ℝ=>Y z.1 z.2) (p,σ p) :=
    hY.contDiffAt ((isOpen_ball.prod isOpen_Iio).mem_nhds ⟨hp,hσ0⟩)
  have hcomp : ContDiffAt ℝ 1 (fun p=>Y p (σ p)) p := by
    have hh := hy.comp p hj
    exact hh
  have hnum : ContDiffAt ℝ 1 (fun p:ShootingFullParams=>leftThreshold p.1) p := by unfold leftThreshold; fun_prop
  have hden : ContDiffAt ℝ 1 (fun p:ShootingFullParams=>2*(1-p.2.2.2)) p := by fun_prop
  have hn : ContDiffAt ℝ 1 (fun p:ShootingFullParams=>shootingN (leftThreshold p.1) p.2.2.2) p :=
    hnum.div hden (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hk.symm))
  exact (hn.sub (hu'.mul hcomp)).sub hZ.snd

end
end ViramelisIV
#print axioms ViramelisIV.joint_full_separation_C1
