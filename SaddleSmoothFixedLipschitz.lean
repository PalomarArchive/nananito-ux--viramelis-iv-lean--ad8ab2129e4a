module
public import PhysicalSaddleCMSmooth
public import SmoothContractionLocalLipschitz

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

def saddleFunctionBox (a b : ℝ) : Set C(SmoothUnitInterval,ℝ) :=
  {Y | ∀ t,Y t∈Icc a b}

theorem saddle_smooth_fixed_map_lipschitz (n : ℕ) (u : C(SmoothUnitInterval,ℝ))
    (p:ShootingFullParams) (a b : ℝ) (L:ℝ≥0)
    (hsec : ∀ Y∈saddleFunctionBox a b,∀ t,saddleCMSecDen u (physicalSaddleCoeffs p,Y) t≠0)
    (hg : ∀ Y∈saddleFunctionBox a b,∀ t,saddleCMGDen u (physicalSaddleCoeffs p,Y) t≠0)
    (hfull : ∀ Y∈saddleFunctionBox a b,∀ t,saddleCMFullDen u (physicalSaddleCoeffs p,Y) t≠0)
    (hLip : ∀ t:SmoothUnitInterval,LipschitzOnWith L (fun y=>jointSaddleField (p,u t,y)+((n:ℝ)+1)*y) (Icc a b)) :
    LipschitzOnWith (L/(n+1:ℝ≥0)) (fun Y=>saddleSmoothFixedMap n u (p,Y)) (saddleFunctionBox a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro Y hY Z hZ
  let A:=fun W:C(SmoothUnitInterval,ℝ)=>physicalSaddleCMLift u (p,W)+((n:ℝ)+1) • W
  have hnorm : ‖A Y-A Z‖≤(L:ℝ)*‖Y-Z‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    unfold A
    simp only [ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    rw [physical_saddle_cm_eval u (p,Y) (hsec Y hY) (hg Y hY) (hfull Y hY),
        physical_saddle_cm_eval u (p,Z) (hsec Z hZ) (hg Z hZ) (hfull Z hZ)]
    have hh := (hLip t).dist_le_mul (Y t) (hY t) (Z t) (hZ t)
    rw [Real.dist_eq,Real.dist_eq] at hh
    rw [Real.norm_eq_abs]
    have hpt := (Y-Z).norm_coe_le_norm t
    change ‖Y t-Z t‖≤‖Y-Z‖ at hpt
    rw [Real.norm_eq_abs] at hpt
    exact le_trans hh (mul_le_mul_of_nonneg_left hpt L.2)
  rw [dist_eq_norm,dist_eq_norm]
  change ‖weightedUnitIntegralCLM n (A Y)-weightedUnitIntegralCLM n (A Z)‖≤_
  rw [←map_sub]
  calc
    _≤‖weightedUnitIntegralCLM n‖*‖A Y-A Z‖ := (weightedUnitIntegralCLM n).le_opNorm _
    _≤(1/((n:ℝ)+1))*((L:ℝ)*‖Y-Z‖) :=
      mul_le_mul (weighted_unit_integral_clm_norm n) hnorm (norm_nonneg _) (by positivity)
    _= _ := by push_cast; ring

end
end ViramelisIV
#print axioms ViramelisIV.saddle_smooth_fixed_map_lipschitz
