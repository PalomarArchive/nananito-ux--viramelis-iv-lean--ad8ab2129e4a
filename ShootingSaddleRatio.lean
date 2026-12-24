module
public import ShootingConnectionIntegrals

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

def shootingSecant (b k n m : ℝ) : ℝ :=
  (shootingK0 b-k)*b/((b-n)*(b-m))

theorem shootingF_secant_exact (b k n m : ℝ) (hn : n≠b) (hm : m≠b) :
    shootingF b k n-shootingF b k m=shootingSecant b k n m*(n-m) := by
  unfold shootingF shootingH shootingSecant shootingK0
  field_simp [sub_ne_zero.mpr hn.symm,sub_ne_zero.mpr hm.symm]
  ring

theorem shooting_secant_positive (b k n m : ℝ) (hb : 0<b) (hk : k<shootingK0 b)
    (hn : n<b) (hm : m<b) :
    0<shootingSecant b k n m := by
  unfold shootingSecant
  exact div_pos (mul_pos (sub_pos.mpr hk) hb) (mul_pos (sub_pos.mpr hn) (sub_pos.mpr hm))

theorem shooting_secant_lower_bound (b k n m : ℝ) (hb : 0<b) (hk : k<shootingK0 b)
    (hn : 0≤n ∧ n<b) (hm : 0≤m ∧ m<b) :
    (shootingK0 b-k)/b≤shootingSecant b k n m := by
  unfold shootingSecant
  apply (div_le_div_iff₀ hb (mul_pos (sub_pos.mpr hn.2) (sub_pos.mpr hm.2))).mpr
  have hh : (b-n)*(b-m)≤b*b := mul_le_mul (by linarith [hn.1]) (by linarith [hm.1]) (by linarith [hm.2]) hb.le
  nlinarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hk.le)]

theorem shooting_saddle_ratio_derivative (x m : ℝ→ℝ) (t b k n H c η : ℝ)
    (hn : n≠b) (hm : m t≠b) (hx : x t≠1) (hFn : shootingF b k n=1)
    (hxd : HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : HasDerivAt m (shootingW b k x m t) t) :
    HasDerivAt (fun z=>(n-m z)/(1-x z))
      ((shootingSecant b k n (m t)+x t*shootingG b H c η (m t))*((n-m t)/(1-x t))-1) t := by
  have hh := (hmd.const_sub n).div (hxd.const_sub 1) (sub_ne_zero.mpr hx.symm)
  convert hh using 1
  unfold shootingW X
  have he:=shootingF_secant_exact b k n (m t) hn hm
  rw [hFn] at he
  field_simp [sub_ne_zero.mpr hx.symm]
  nlinarith only [he,
    show (shootingSecant b k n (m t)*(n-m t))*(1-x t)=(1-shootingF b k (m t))*(1-x t) by rw [←he]]

end
end ViramelisIV
#print axioms ViramelisIV.shootingF_secant_exact
#print axioms ViramelisIV.shooting_secant_positive
#print axioms ViramelisIV.shooting_secant_lower_bound
#print axioms ViramelisIV.shooting_saddle_ratio_derivative
