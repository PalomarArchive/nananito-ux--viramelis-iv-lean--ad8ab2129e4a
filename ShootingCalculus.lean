module
public import DynamicsStrip
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section


namespace ViramelisIV
noncomputable section

def shootingG (b H c η m : ℝ) : ℝ := activeF b H c m/(η*M m*(b-m))
def shootingSlope (b k m : ℝ) : ℝ := (1/(2*b)-k)*b/(b-m)^2

theorem shootingH_derivative (b m : ℝ) (hm : m≠b) :
    HasDerivAt (shootingH b) (b/(b-m)^2) m := by
  have hh : HasDerivAt (fun z : ℝ => b-z) (-1) m := (hasDerivAt_id m).const_sub b
  have hv := (hasDerivAt_id m).div hh (sub_ne_zero.mpr (Ne.symm hm))
  convert hv using 1
  · rfl
  · simp only [id_eq,one_mul,mul_neg_one]
    ring

theorem shootingF_derivative (b k m : ℝ) (hm : m≠b) :
    HasDerivAt (shootingF b k) (shootingSlope b k m) m := by
  have h := ((shootingH_derivative b m hm).const_mul (1/(2*b)-k)).const_add (1/(2*b))
  convert h using 1
  · rfl
  · unfold shootingSlope
    ring

theorem shooting_rescaled_normal (b k x m : ℝ) (hb : b≠0) (hm : m≠b) :
    activeB b k x m / (b-m) = shootingF b k m - x := by
  rw [shooting_nullcline b k m hb hm,activeB_factor b k x m hm]
  field_simp [sub_ne_zero.mpr (Ne.symm hm)]
  ring

theorem shooting_energy_increasing (b H c k η _x m l : ℝ)
    (hb : b≠0) (hm : 0<m ∧ m<b) (hl : 0<l ∧ l<b)
    (hη : 0<η) (hm1 : m<1) (hk : k<1/(2*b)) (hf : activeF b H c l=0) (hne : m≠l) :
    0 < (shootingF b k m-shootingF b k l)*shootingG b H c η m := by
  have hd : 0<(1/(2*b)-k) := sub_pos.mpr hk
  have hp : 0< (b-m)*(b-l) := mul_pos (sub_pos.mpr hm.2) (sub_pos.mpr hl.2)
  have he : shootingF b k m-shootingF b k l =
      (1/(2*b)-k)*b*(m-l)/((b-m)*(b-l)) := by
    unfold shootingF shootingH
    field_simp [hb,sub_ne_zero.mpr (Ne.symm hm.2.ne),sub_ne_zero.mpr (Ne.symm hl.2.ne)]
    ring
  have heG : activeF b H c m=(m-l)*(2*b-m-l)/2 := by
    unfold activeF at *
    nlinarith
  have hM : 0 < M m := by unfold M; exact mul_pos hm.1 (sub_pos.mpr hm1)
  have hden : 0 < η*M m*(b-m) := mul_pos (mul_pos hη hM) (sub_pos.mpr hm.2)
  have hnum : 0 < (1/(2*b)-k)*b*(m-l)^2*(2*b-m-l) :=
    mul_pos (mul_pos (mul_pos hd (by linarith [hm.1,hm.2])) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (by linarith [hm.2,hl.2])
  rw [he,shootingG,heG]
  rw [show (1/(2*b)-k)*b*(m-l)/((b-m)*(b-l))*((m-l)*(2*b-m-l)/2/(η*M m*(b-m))) =
      ((1/(2*b)-k)*b*(m-l)^2*(2*b-m-l))/(2*((b-m)*(b-l))*(η*M m*(b-m))) by
    field_simp [hp.ne',hden.ne']]
  exact div_pos hnum (by positivity)

theorem shooting_variation_w (x m E : ℝ → ℝ) (t b k H c η : ℝ)
    (hm : m t≠b)
    (hxd : HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : HasDerivAt m (shootingF b k (m t)-x t) t)
    (hEd : HasDerivAt E (-E t*shootingSlope b k (m t)) t) :
    HasDerivAt (fun s => E s*(shootingF b k (m s)-x s))
      (-E t*X (x t)*shootingG b H c η (m t)) t := by
  have hF := (shootingF_derivative b k (m t) hm).comp t hmd
  have h := hEd.mul (hF.sub hxd)
  convert h using 1
  · rfl
  · simp only [Pi.sub_apply,Function.comp_apply]
    ring

theorem shooting_variation_h (x m E : ℝ → ℝ) (t b k : ℝ)
    (hm : m t≠b)
    (hmd : HasDerivAt m (shootingF b k (m t)-x t) t)
    (hEd : HasDerivAt E (-E t*shootingSlope b k (m t)) t) :
    HasDerivAt (fun s => E s*shootingH b (m s))
      (E t*(b/(b-m t)^2)*(1/(2*b)-x t)) t := by
  have hh := (shootingH_derivative b (m t) hm).comp t hmd
  have h := hEd.mul hh
  convert h using 1
  · rfl
  · simp only [Function.comp_apply]
    unfold shootingSlope shootingF
    ring

theorem shooting_endpoint_order (a b l k : ℝ)
    (ha : 0<a) (hab : 2*b=1+a) (hal : a<l) (hlb : l<b)
    (hk1 : 1-a/(2*l)<k) (hk2 : k<1/(2*b)) :
    a<l ∧ l<a/(2*(1-k)) ∧ a/(2*(1-k))<b := by
  have hb : 0<b := by linarith
  have h2b : 0<2*b := by positivity
  have h2l : 0<2*l := by linarith
  have hk2' := (lt_div_iff₀ h2b).mp hk2
  have hK : k<1 := by
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (show 0≤k-1 by linarith) h2b.le]
  have hden : 0<2*(1-k) := by positivity
  refine ⟨hal,(lt_div_iff₀ hden).mpr ?_,(div_lt_iff₀ hden).mpr ?_⟩
  · have hh : a/(2*l)>1-k := by linarith
    have hh' := (lt_div_iff₀ h2l).mp hh
    nlinarith
  · nlinarith

end
end ViramelisIV
#print axioms ViramelisIV.shootingH_derivative
#print axioms ViramelisIV.shootingF_derivative
#print axioms ViramelisIV.shooting_rescaled_normal
#print axioms ViramelisIV.shooting_energy_increasing
#print axioms ViramelisIV.shooting_variation_w
#print axioms ViramelisIV.shooting_variation_h
#print axioms ViramelisIV.shooting_endpoint_order
