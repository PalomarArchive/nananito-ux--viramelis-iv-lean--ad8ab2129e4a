module
public import ShootingNearReturn

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem clipped_shooting_resize_agrees (Z W : ℝ→ℝ→ℝ×ℝ) (A N N' a b H c k η T : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A) (hAN : A≤N) (hNN : N≤N') (hNb : N'<b)
    (hη : 0<η) (_hT : 0≤T)
    (hZ : ∀ j,Z j 0=(shootingF b j a,a) ∧
      ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t)
    (hW : ∀ j,W j 0=(shootingF b j a,a) ∧
      ∀ t,HasDerivAt (W j) (clippedShootingField A N' b H c j η (W j t)) t)
    (hstay : ∀ t∈Icc 0 T,(Z k t).2∈Icc A N) :
    ∀ t∈Icc 0 T,Z k t=W k t := by
  obtain ⟨K,L,hLip,_⟩ := clampRect_extension (shootingVector b H c k η) A N' (le_trans hAN hNN)
    (shootingVector_contDiffOn b H c k η A N' hb hA hNb hη)
  have heq : ∀ t∈Icc 0 T,clippedShootingField A N b H c k η (Z k t)=clippedShootingField A N' b H c k η (Z k t) := by
    intro t ht
    have hm := hstay t ht
    unfold clippedShootingField clampRect
    simp only [Function.comp_apply,clampReal_eq A N (Z k t).2 hm,
      clampReal_eq A N' (Z k t).2 ⟨hm.1,le_trans hm.2 hNN⟩]
  intro t ht
  have hh := dist_le_of_approx_trajectories_ODE
    (v:=fun _ z=>clippedShootingField A N' b H c k η z)
    (f:=Z k) (g:=W k)
    (f':=fun t=>clippedShootingField A N b H c k η (Z k t))
    (g':=fun t=>clippedShootingField A N' b H c k η (W k t))
    (a:=0) (b:=T) (K:=K) (εf:=0) (εg:=0) (δ:=0)
    (fun _=>hLip)
    (fun u hu=>((hZ k).2 u).continuousAt.continuousWithinAt)
    (fun u hu=>((hZ k).2 u).hasDerivWithinAt)
    (fun u hu=>by rw [heq u ⟨hu.1,hu.2.le⟩,dist_self])
    (fun u hu=>((hW k).2 u).continuousAt.continuousWithinAt)
    (fun u hu=>((hW k).2 u).hasDerivWithinAt)
    (fun u hu=>by simp)
    (by rw [(hZ k).1,(hW k).1,dist_self])
    t ht
  have hz : gronwallBound 0 K (0+0) (t-0)=0 := by simp [gronwallBound]
  exact dist_eq_zero.mp (le_antisymm (hh.trans_eq hz) dist_nonneg)

theorem shootingN_critical_eq (a b : ℝ) (hb : 0<b) (ha : 0<a) (hab : 2*b=1+a) :
    shootingN a (shootingK0 b)=b := by
  have h : 0<1-(1/(2*b)) := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ (show 0<2*b by positivity)).mpr (by linarith)
  unfold shootingN shootingK0
  apply (div_eq_iff (show 2*(1-1/(2*b))≠0 by positivity)).mpr
  field_simp [hb.ne']
  nlinarith

theorem shootingN_strictMono (a : ℝ) (ha : 0<a) :
    StrictMonoOn (shootingN a) (Iio 1) := by
  intro u hu v hv huv
  unfold shootingN
  apply (div_lt_div_iff₀ (show 0<2*(1-u) by linarith [show u<1 from hu]) (show 0<2*(1-v) by linarith [show v<1 from hv])).mpr
  nlinarith

end
end ViramelisIV
#print axioms ViramelisIV.clipped_shooting_resize_agrees
#print axioms ViramelisIV.shootingN_critical_eq
#print axioms ViramelisIV.shootingN_strictMono
