module
public import ShootingIntegral

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shootingF_at_tangent (a b k : ℝ) (hb : 0<b) (hab : a<b) :
    shootingF b k a=(1/2-k*a)/(b-a) := by
  rw [shooting_nullcline b k a hb.ne' hab.ne]
  unfold nullcline
  field_simp [sub_ne_zero.mpr hab.ne,sub_ne_zero.mpr hab.ne']
  ring

theorem shootingF_at_saddle (a b k : ℝ) (hb : 0<b) (hab : 2*b=1+a)
    (hk : k<1) (hn : a/(2*(1-k))<b) :
    shootingF b k (a/(2*(1-k)))=1 := by
  rw [shooting_nullcline b k _ hb.ne' hn.ne]
  have h := shooting_exit_threshold a b k hab hk
  rw [activeB_factor b k 1 _ hn.ne,mul_eq_zero] at h
  exact sub_eq_zero.mp (h.resolve_left (sub_ne_zero.mpr hn.ne)) |>.symm

theorem shooting_connection_integral_zero (x m E : ℝ→ℝ) (s a b k H c η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<b) (hab : 2*b=1+a)
    (hk : k<1/(2*b)) (hk1 : k<1) (hη : 0<η) (hn : a/(2*(1-k))<b)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<b) ∧ 0<E t)
    (hxd : ∀ u≥s,HasDerivAt x (X (x u)*shootingG b H c η (m u)) u)
    (hmd : ∀ u≥s,HasDerivAt m (shootingF b k (m u)-x u) u)
    (hEd : ∀ u≥s,HasDerivAt E (-E u*shootingSlope b k (m u)) u)
    (hstart : m s=a ∧ x s=(1/2-k*a)/(b-a))
    (hx : Tendsto x atTop (𝓝 1)) (hm : Tendsto m atTop (𝓝 (a/(2*(1-k))))) :
    Tendsto (fun t=>∫ u in s..t,E u*X (x u)*shootingG b H c η (m u)) atTop (𝓝 0) := by
  let n:=a/(2*(1-k))
  have hsF : shootingF b k (m s)=x s := by rw [hstart.1,hstart.2,shootingF_at_tangent a b k hb.1 ha.2]
  have hE := shooting_factor_decay E m s b k hb.1 hk
    (fun t ht=>⟨(hstate t ht).2.2,(hstate t ht).2.1.1.le,(hstate t ht).2.1.2⟩) hEd
  have hcF : ContinuousAt (shootingF b k) n := (shootingF_derivative b k n hn.ne).continuousAt
  have hFn : shootingF b k n=1 := shootingF_at_saddle a b k hb.1 hab hk1 hn
  have hlim := hcF.tendsto.comp hm
  change Tendsto (fun t=>shootingF b k (m t)) atTop (𝓝 (shootingF b k n)) at hlim
  rw [hFn] at hlim
  have hEnd := hE.mul (hlim.sub hx)
  simp only [sub_self,mul_zero] at hEnd
  apply shooting_integral_cancellation x m E s b k H c η
    (fun u hu=>(hstate u hu).2.1.2.ne) hxd hmd hEd _ hsF hEnd
  intro t ht
  have hcx : ContinuousOn x (uIcc s t) := fun u hu=>(hxd u (by rw [uIcc_of_le ht] at hu; exact hu.1)).continuousAt.continuousWithinAt
  have hcm : ContinuousOn m (uIcc s t) := fun u hu=>(hmd u (by rw [uIcc_of_le ht] at hu; exact hu.1)).continuousAt.continuousWithinAt
  have hcE : ContinuousOn E (uIcc s t) := fun u hu=>(hEd u (by rw [uIcc_of_le ht] at hu; exact hu.1)).continuousAt.continuousWithinAt
  have hnum : ContinuousOn (fun u=>activeF b H c (m u)) (uIcc s t) := by unfold activeF; fun_prop
  have hden : ContinuousOn (fun u=>η*M (m u)*(b-m u)) (uIcc s t) := by unfold M; fun_prop
  have hG : ContinuousOn (fun u=>shootingG b H c η (m u)) (uIcc s t) := by
    unfold shootingG
    apply hnum.div hden
    intro u hu
    have hh := hstate u (by rw [uIcc_of_le ht] at hu; exact hu.1)
    unfold M
    exact (mul_pos (mul_pos hη (mul_pos hh.2.1.1 (sub_pos.mpr (lt_trans hh.2.1.2 hb.2)))) (sub_pos.mpr hh.2.1.2)).ne'
  have hcX : ContinuousOn (fun u=>X (x u)) (uIcc s t) := by unfold X; fun_prop
  exact ((hcE.mul hcX).mul hG).intervalIntegrable

end
end ViramelisIV
#print axioms ViramelisIV.shootingF_at_tangent
#print axioms ViramelisIV.shootingF_at_saddle
#print axioms ViramelisIV.shooting_connection_integral_zero
