module
public import ShootingConnectionExistence

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem planar_variation_determinant (E w g u v : ℝ→ℝ) (t Fm Xc gm P Q : ℝ)
    (hE : HasDerivAt E (-E t*Fm) t)
    (hw : HasDerivAt w (Fm*w t-Xc*g t) t)
    (hg : HasDerivAt g (gm*w t) t)
    (hu : HasDerivAt u (gm*v t+P) t)
    (hv : HasDerivAt v (Fm*v t-Xc*u t+Q) t) :
    HasDerivAt (fun z=>E z*(w z*u z-g z*v z)) (E t*(w t*P-g t*Q)) t := by
  convert hE.mul ((hw.mul hu).sub (hg.mul hv)) using 1
  simp only [Pi.sub_apply,Pi.mul_apply]
  ring

theorem planar_variation_integral (E w g u v Fm Xc gm P Q : ℝ→ℝ) (s t : ℝ)
    (hst : s≤t)
    (hE : ∀ z∈Icc s t,HasDerivAt E (-E z*Fm z) z)
    (hw : ∀ z∈Icc s t,HasDerivAt w (Fm z*w z-Xc z*g z) z)
    (hg : ∀ z∈Icc s t,HasDerivAt g (gm z*w z) z)
    (hu : ∀ z∈Icc s t,HasDerivAt u (gm z*v z+P z) z)
    (hv : ∀ z∈Icc s t,HasDerivAt v (Fm z*v z-Xc z*u z+Q z) z)
    (hint : IntervalIntegrable (fun z=>E z*(w z*P z-g z*Q z)) volume s t) :
    (∫ z in s..t,E z*(w z*P z-g z*Q z)) =
      E t*(w t*u t-g t*v t)-E s*(w s*u s-g s*v s) := by
  have hh : ∀ z∈uIcc s t,HasDerivAt (fun z=>E z*(w z*u z-g z*v z)) (E z*(w z*P z-g z*Q z)) z := by
    intro z hz
    rw [uIcc_of_le hst] at hz
    exact planar_variation_determinant E w g u v z (Fm z) (Xc z) (gm z) (P z) (Q z)
      (hE z hz) (hw z hz) (hg z hz) (hu z hz) (hv z hz)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hh hint

theorem planar_variation_section_jump (El wl gl ul vl ur vr : ℝ)
    (hEl : 0<El) (hwl : 0<wl) :
    (El*(wl*ul-gl*vl)-El*(wl*ur-gl*vr))/(El*wl)=
      (ul-gl/wl*vl)-(ur-gl/wl*vr) := by
  field_simp [hEl.ne',hwl.ne']

theorem shooting_variation_initial_boundary_vanishes (E g u : ℝ) :
    E*(0*u-g*0)=0 := by ring

end
end ViramelisIV
#print axioms ViramelisIV.planar_variation_determinant
#print axioms ViramelisIV.planar_variation_integral
#print axioms ViramelisIV.planar_variation_section_jump
#print axioms ViramelisIV.shooting_variation_initial_boundary_vanishes
