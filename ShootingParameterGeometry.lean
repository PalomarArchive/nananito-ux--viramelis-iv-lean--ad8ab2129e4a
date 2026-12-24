module
public import ShootingRobustContact

@[expose] public section


open Set
namespace ViramelisIV
noncomputable section

def shootingK0 (b : ℝ) : ℝ := 1/(2*b)
def shootingDl (a l : ℝ) : ℝ := 1-a/(2*l)
def shootingN (a k : ℝ) : ℝ := a/(2*(1-k))

theorem shooting_parameter_geometry (a b l k : ℝ)
    (ha : 0<a ∧ a<l) (hl : l<b) (hb : b<1) (hab : 2*b=1+a)
    (hk : shootingDl a l<k ∧ k<shootingK0 b) :
    1/2<shootingK0 b ∧ shootingK0 b<1 ∧ 1/2<k ∧ k<1 ∧
    a<l ∧ l<shootingN a k ∧ shootingN a k<b ∧
    shootingF b k (shootingN a k)=1 ∧
    shootingK0 b<shootingF b k a ∧ shootingF b k a<1 := by
  have hb0 : 0<b := by linarith [ha.1,ha.2,hl]
  have hK0 : 1/2<shootingK0 b ∧ shootingK0 b<1 := by
    unfold shootingK0
    exact ⟨(lt_div_iff₀ (show 0<2*b by positivity)).mpr (by linarith), (div_lt_iff₀ (show 0<2*b by positivity)).mpr (by linarith [ha.1])⟩
  have hDl1 := (shooting_Dl_parameters a b l ha hl hb hab).1
  have hk1 : 1/2<k := lt_trans hDl1 hk.1
  have hk2 : k<1 := lt_trans hk.2 hK0.2
  have hgeom : a<l ∧ l<shootingN a k ∧ shootingN a k<b :=
    shooting_endpoint_order a b l k ha.1 hab ha.2 hl hk.1 hk.2
  have hFn : shootingF b k (shootingN a k)=1 :=
    shootingF_at_saddle a b k hb0 hab hk2 hgeom.2.2
  have hFa : shootingK0 b<shootingF b k a := by
    have hh : 0<(shootingK0 b-k)*shootingH b a := mul_pos (sub_pos.mpr hk.2)
      (by unfold shootingH; exact div_pos ha.1 (sub_pos.mpr (lt_trans ha.2 hl)))
    unfold shootingK0 at ⊢ hh
    unfold shootingF
    linarith
  have hFa1 : shootingF b k a<1 := by
    rw [← hFn]
    exact shooting_F_strictMono b k hb0 hk.2
      ⟨ha.1,lt_trans ha.2 hl⟩ ⟨by linarith [ha.1,ha.2,hgeom.2.1],hgeom.2.2⟩
      (lt_trans ha.2 hgeom.2.1)
  exact ⟨hK0.1,hK0.2,hk1,hk2,hgeom.1,hgeom.2.1,hgeom.2.2,hFn,hFa,hFa1⟩

theorem shootingN_continuous_below_one (a : ℝ) : ContinuousOn (shootingN a) (Iio 1) := by
  have hd : ContinuousOn (fun k:ℝ=>2*(1-k)) (Iio 1) := by fun_prop
  exact continuous_const.continuousOn.div hd (fun k hk=>by have hh : k<1 := hk; change (2:ℝ)*(1-k)≠0; exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hh.ne'))

end
end ViramelisIV
#print axioms ViramelisIV.shooting_parameter_geometry
#print axioms ViramelisIV.shootingN_continuous_below_one
