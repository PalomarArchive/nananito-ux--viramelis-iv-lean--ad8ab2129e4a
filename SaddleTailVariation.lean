module
public import SaddleMovingSection
public import ShootingVariationalDeterminant

@[expose] public section


open Set Filter MeasureTheory
namespace ViramelisIV
noncomputable section

theorem saddle_tail_variation_derivative (u σ V : ℝ→ℝ) (t n' w g Fm gm P Q : ℝ)
    (hu0 : u t≠0) (hg0 : g≠0) (hx0 : 1-u t≠0)
    (hud : HasDerivAt u (-u t*(1-u t)*g) t)
    (hσd : HasDerivAt σ (-(1-u t)*g) t)
    (hVd : HasDerivAt V
      ((Fm*(n'-u t*V (σ t))+Q)/(u t*(1-u t)*g)-
       w*(gm*(n'-u t*V (σ t))+P)/(u t*(1-u t)*g^2)-V (σ t)) (σ t)) :
    HasDerivAt (fun s=>n'-u s*V (σ s))
      (Fm*(n'-u t*V (σ t))+Q-(w/g)*(gm*(n'-u t*V (σ t))+P)) t := by
  have hh := (hud.mul (hVd.comp t hσd)).const_sub n'
  convert hh using 1
  · rfl
  · simp only [Function.comp_apply]
    field_simp [hu0,hg0,hx0]
    ring

theorem saddle_tail_determinant_derivative (E g v : ℝ→ℝ) (t w Fm gm P Q : ℝ)
    (hg0 : g t≠0)
    (hE : HasDerivAt E (-E t*Fm) t)
    (hg : HasDerivAt g (gm*w) t)
    (hv : HasDerivAt v (Fm*v t+Q-(w/g t)*(gm*v t+P)) t) :
    HasDerivAt (fun s=>-E s*g s*v s) (E t*(w*P-g t*Q)) t := by
  convert (hE.neg.mul hg).mul hv using 1
  simp only [Pi.mul_apply,Pi.neg_apply]
  field_simp [hg0]
  ring

theorem shooting_local_separation_determinant (E g w X dx dm stable : ℝ) (hg : g≠0) (hX : X≠0) :
    E*(w*(dx/X)-g*dm)-(-E*g*stable)=
      -E*g*(dm-(stable+(w/(X*g))*dx)) := by
  field_simp [hg,hX]
  ring

end
end ViramelisIV
#print axioms ViramelisIV.saddle_tail_variation_derivative
#print axioms ViramelisIV.saddle_tail_determinant_derivative
#print axioms ViramelisIV.shooting_local_separation_determinant
