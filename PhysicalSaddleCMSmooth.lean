module
public import SaddleCMLiftSmooth
public import WeightedUnitIntegral

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def physicalSaddleCoeffs (p:ShootingFullParams) : SaddleCoeffs :=
  (center p.1,shootingN (leftThreshold p.1) p.2.2.2,height p.1,p.2.1,p.2.2.1,
    (shootingK0 (center p.1)-p.2.2.2)*center p.1)

theorem physical_saddle_coeffs_smooth (p:ShootingFullParams)
    (hk : p.2.2.2≠1) (hb : center p.1≠0) :
    ContDiffAt ℝ (⊤:ℕ∞) physicalSaddleCoeffs p := by
  let Q:=fun z:ShootingFullParams=>z.1
  let K:=fun z:ShootingFullParams=>z.2.2.2
  have hQ : ContDiffAt ℝ (⊤:ℕ∞) Q p := by unfold Q; fun_prop
  have hK : ContDiffAt ℝ (⊤:ℕ∞) K p := by unfold K; fun_prop
  have hB : ContDiffAt ℝ (⊤:ℕ∞) (fun z=>center (Q z)) p := by unfold center; fun_prop
  have hA : ContDiffAt ℝ (⊤:ℕ∞) (fun z=>leftThreshold (Q z)) p := by unfold leftThreshold; fun_prop
  have hH : ContDiffAt ℝ (⊤:ℕ∞) (fun z=>height (Q z)) p := by unfold height; fun_prop
  have hN : ContDiffAt ℝ (⊤:ℕ∞) (fun z=>shootingN (leftThreshold (Q z)) (K z)) p := by
    unfold shootingN
    exact hA.div (contDiffAt_const.mul (contDiffAt_const.sub hK)) (by
      unfold K; exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hk.symm))
  have hk0 : ContDiffAt ℝ (⊤:ℕ∞) (fun z=>shootingK0 (center (Q z))) p := by
    unfold shootingK0
    exact contDiffAt_const.div (contDiffAt_const.mul hB) (by unfold Q; exact mul_ne_zero (by norm_num) hb)
  have hc : ContDiffAt ℝ (⊤:ℕ∞) (fun z:ShootingFullParams=>z.2.1) p := by fun_prop
  have hη : ContDiffAt ℝ (⊤:ℕ∞) (fun z:ShootingFullParams=>z.2.2.1) p := by fun_prop
  exact hB.prodMk (hN.prodMk (hH.prodMk (hc.prodMk (hη.prodMk ((hk0.sub hK).mul hB)))))

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

def physicalSaddleCMLift (u : C(K,ℝ)) (z : ShootingFullParams×C(K,ℝ)) : C(K,ℝ) :=
  saddleCMLift u (physicalSaddleCoeffs z.1,z.2)

omit [CompactSpace K] in
theorem physical_saddle_cm_eval (u : C(K,ℝ)) (z : ShootingFullParams×C(K,ℝ))
    (hsec : ∀ t,saddleCMSecDen u (physicalSaddleCoeffs z.1,z.2) t≠0)
    (hg : ∀ t,saddleCMGDen u (physicalSaddleCoeffs z.1,z.2) t≠0)
    (hfull : ∀ t,saddleCMFullDen u (physicalSaddleCoeffs z.1,z.2) t≠0) (t : K) :
    physicalSaddleCMLift u z t=jointSaddleField (z.1,u t,z.2 t) := by
  unfold physicalSaddleCMLift
  rw [saddleCM_lift_eval _ _ hsec hg hfull]
  rfl

theorem physical_saddle_cm_smooth (u : C(K,ℝ)) (z : ShootingFullParams×C(K,ℝ))
    (hk : z.1.2.2.2≠1) (hb : center z.1.1≠0)
    (hsec : ∀ t,saddleCMSecDen u (physicalSaddleCoeffs z.1,z.2) t≠0)
    (hg : ∀ t,saddleCMGDen u (physicalSaddleCoeffs z.1,z.2) t≠0)
    (hfull : ∀ t,saddleCMFullDen u (physicalSaddleCoeffs z.1,z.2) t≠0) :
    ContDiffAt ℝ (⊤:ℕ∞) (physicalSaddleCMLift u) z := by
  have hp := (physical_saddle_coeffs_smooth z.1 hk hb).comp z contDiffAt_fst
  exact (saddleCM_lift_smooth u (physicalSaddleCoeffs z.1,z.2) hsec hg hfull).comp z (hp.prodMk contDiffAt_snd)

def saddleSmoothFixedMap (n : ℕ) (u : C(SmoothUnitInterval,ℝ))
    (z : ShootingFullParams×C(SmoothUnitInterval,ℝ)) : C(SmoothUnitInterval,ℝ) :=
  weightedUnitIntegralCLM n (physicalSaddleCMLift u z+((n:ℝ)+1) • z.2)

theorem saddle_smooth_fixed_map_smooth (n : ℕ) (u : C(SmoothUnitInterval,ℝ))
    (z : ShootingFullParams×C(SmoothUnitInterval,ℝ))
    (hk : z.1.2.2.2≠1) (hb : center z.1.1≠0)
    (hsec : ∀ t,saddleCMSecDen u (physicalSaddleCoeffs z.1,z.2) t≠0)
    (hg : ∀ t,saddleCMGDen u (physicalSaddleCoeffs z.1,z.2) t≠0)
    (hfull : ∀ t,saddleCMFullDen u (physicalSaddleCoeffs z.1,z.2) t≠0) :
    ContDiffAt ℝ (⊤:ℕ∞) (saddleSmoothFixedMap n u) z := by
  have hs := physical_saddle_cm_smooth u z hk hb hsec hg hfull
  have hY : ContDiffAt ℝ (⊤:ℕ∞) (fun v:ShootingFullParams×C(SmoothUnitInterval,ℝ)=>v.2) z := by fun_prop
  exact ((weightedUnitIntegralCLM n).contDiff.contDiffAt).comp z (hs.add (hY.const_smul ((n:ℝ)+1)))

end
end ViramelisIV
#print axioms ViramelisIV.physical_saddle_coeffs_smooth
#print axioms ViramelisIV.physical_saddle_cm_eval
#print axioms ViramelisIV.physical_saddle_cm_smooth
#print axioms ViramelisIV.saddle_smooth_fixed_map_smooth
