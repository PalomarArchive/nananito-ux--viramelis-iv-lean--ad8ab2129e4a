module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import GivenVariationsSeparation
public import JointFiniteDirectional
public import JointLinePartials
public import JointFullPhysicalFamily

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

def fullKCLine (q c η k κ χ : ℝ) (τ : ℝ) : ShootingFullParams :=
  (q,c+χ*τ,η,k+κ*τ)

def fullKCDirection (κ χ : ℝ) : ShootingFullParams := (0,χ,0,κ)

theorem fullKCLine_eq (q c η k κ χ τ : ℝ) :
    fullKCLine q c η k κ χ τ=(q,c,η,k)+(τ • fullKCDirection κ χ) := by
  unfold fullKCLine fullKCDirection
  ext <;> simp [smul_eq_mul,mul_comm]

theorem full_saddle_line_eq (q c η k κ χ : ℝ) :
    jointLineField jointSaddleField (q,c,η,k) (fullKCDirection κ χ)=
    saddleFamilyField (leftThreshold q) (center q) (height q) c k η κ χ := by
  funext z
  unfold jointLineField
  rw [←fullKCLine_eq]
  rfl

theorem full_shooting_line_eq (q c η k κ χ : ℝ) :
    jointFiniteLineField jointFullShootingField (q,c,η,k) (fullKCDirection κ χ)=
    paramShooting (center q) (height q) c k η κ χ := by
  funext z
  unfold jointFiniteLineField
  rw [←fullKCLine_eq]
  rfl

theorem full_shooting_line_fderiv (q c η k κ χ τ : ℝ) (z v : ℝ×ℝ)
    (hCD : ContDiffAt ℝ 1 jointFullShootingField (fullKCLine q c η k κ χ τ,z)) :
    (fderiv ℝ (paramShooting (center q) (height q) c k η κ χ) (τ,z)) (1,v)=
      (fderiv ℝ jointFullShootingField (fullKCLine q c η k κ χ τ,z)) (fullKCDirection κ χ,v) := by
  let d:=fullKCDirection κ χ
  let p:=fullKCLine q c η k κ χ τ
  let G:=paramShooting (center q) (height q) c k η κ χ
  have he : fullKCLine q c η k κ χ τ=(q,c,η,k)+τ • d := fullKCLine_eq q c η k κ χ τ
  have hline : ContDiffAt ℝ 1 (fun w:ℝ×(ℝ×ℝ)=>((q,c,η,k)+w.1 • d,w.2)) (τ,z) := by fun_prop
  have hCD' : ContDiffAt ℝ 1 jointFullShootingField ((q,c,η,k)+τ • d,z) := by rw [←he]; exact hCD
  have hg : ContDiffAt ℝ 1 G (τ,z) := by
    unfold G
    rw [←full_shooting_line_eq]
    exact hCD'.comp (τ,z) hline
  have hv : HasDerivAt (fun w:ℝ=>z+w • v) v 0 := by
    convert ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z using 1 <;> simp [id_eq]
  have hτ : HasDerivAt (fun w:ℝ=>τ+w) 1 0 := (hasDerivAt_id (0:ℝ)).const_add τ
  have hp : HasDerivAt (fun w:ℝ=>p+w • d) d 0 := by
    convert ((hasDerivAt_id (0:ℝ)).smul_const d).const_add p using 1 <;> simp [id_eq]
  have hf1 : HasFDerivAt G (fderiv ℝ G (τ,z)) (τ+0,z+(0:ℝ) • v) := by simpa only [add_zero,zero_smul] using (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf2 : HasFDerivAt jointFullShootingField (fderiv ℝ jointFullShootingField (p,z)) (p+(0:ℝ) • d,z+(0:ℝ) • v) := by
    simpa only [zero_smul,add_zero] using (hCD.differentiableAt (by norm_num)).hasFDerivAt
  have h1 := hf1.comp_hasDerivAt 0 (hτ.prodMk hv)
  have h2 := hf2.comp_hasDerivAt 0 (hp.prodMk hv)
  have hfun : (G ∘ fun w:ℝ=>(τ+w,z+w • v))=(jointFullShootingField ∘ fun w:ℝ=>(p+w • d,z+w • v)) := by
    funext w
    unfold G
    rw [←full_shooting_line_eq]
    simp only [Function.comp_apply,jointFiniteLineField]
    change jointFullShootingField ((q,c,η,k)+(τ+w) • d,z+w • v)=jointFullShootingField (fullKCLine q c η k κ χ τ+w • d,z+w • v)
    rw [he,add_smul,add_assoc]
  rw [hfun] at h1
  exact h1.unique h2

end
end ViramelisIV
#print axioms ViramelisIV.fullKCLine_eq
#print axioms ViramelisIV.full_saddle_line_eq
#print axioms ViramelisIV.full_shooting_line_eq
#print axioms ViramelisIV.full_shooting_line_fderiv
