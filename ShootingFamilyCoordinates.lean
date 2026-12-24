module
public import CriticalActiveReturn

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem clipped_shooting_family_coordinates (Z : ℝ→ℝ→ℝ×ℝ) (A N a b H c k η : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A) (hAN : A≤N) (hNb : N<b) (hη : 0<η)
    (hFa : 0<shootingF b k a ∧ shootingF b k a<1)
    (hZ : ∀ j,Z j 0=(shootingF b j a,a) ∧
      ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t) :
    let x:=fun t=>(Z k t).1
    let m:=fun t=>(Z k t).2
    Continuous x ∧ Continuous m ∧ (∀ t≥0,0<x t ∧ x t<1) ∧
    (m 0=a ∧ x 0=shootingF b k a) ∧
    (∀ t≥0,m t∈Icc A N → HasDerivAt x (X (x t)*shootingG b H c η (m t)) t) ∧
    (∀ t≥0,m t∈Icc A N → HasDerivAt m (shootingW b k x m t) t) := by
  dsimp only
  let z:=Z k
  let x:=fun t=>(z t).1
  let m:=fun t=>(z t).2
  have hz0 := (hZ k).1
  have hzd := (hZ k).2
  have hcz : Continuous z := continuous_iff_continuousAt.mpr fun t=>(hzd t).continuousAt
  have hcx : Continuous x := continuous_fst.comp hcz
  have hcm : Continuous m := continuous_snd.comp hcz
  have hx0 : x 0=shootingF b k a := congrArg Prod.fst hz0
  have hm0 : m 0=a := congrArg Prod.snd hz0
  have hxdClip : ∀ t,HasDerivAt x (X (clampReal 0 1 (x t))*shootingG b H c η (clampReal A N (m t))) t := by
    intro t
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hzd t)
  have hmdClip : ∀ t,HasDerivAt m (shootingF b k (clampReal A N (m t))-clampReal 0 1 (x t)) t := by
    intro t
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hzd t)
  have hcv : Continuous (fun t=>shootingG b H c η (clampReal A N (m t))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let r:=clampReal A N (m t)
    have hr := clampReal_mem A N (m t) hAN
    have hr' : 0<r ∧ r<b := ⟨lt_of_lt_of_le hA hr.1,lt_of_le_of_lt hr.2 hNb⟩
    have hnum : ContinuousAt (activeF b H c) r := by unfold activeF; fun_prop
    have hden : ContinuousAt (fun m:ℝ=>η*M m*(b-m)) r := by unfold M; fun_prop
    have hG : ContinuousAt (shootingG b H c η) r := hnum.div hden (by
      unfold M
      exact (mul_pos (mul_pos hη (mul_pos hr'.1 (sub_pos.mpr (lt_trans hr'.2 hb.2)))) (sub_pos.mpr hr'.2)).ne')
    have hcl : ContinuousAt (fun u=>clampReal A N (m u)) t := ((clampReal_lipschitz A N).continuous.comp hcm).continuousAt
    exact ContinuousAt.comp_of_eq (f:=fun u : ℝ=>clampReal A N (m u)) (x:=t) (y:=r) hG hcl rfl
  have hxin : ∀ t≥0,0<x t ∧ x t<1 :=
    clipped_logistic_interior x (fun t=>shootingG b H c η (clampReal A N (m t))) 0 (by rw [hx0]; exact hFa)
      hcx hcv (fun t _=>hxdClip t)
  refine ⟨hcx,hcm,hxin,⟨hm0,hx0⟩,?_,?_⟩
  · intro t ht hm
    simpa only [clampReal_eq 0 1 (x t) ⟨(hxin t ht).1.le,(hxin t ht).2.le⟩,clampReal_eq A N (m t) hm] using hxdClip t
  · intro t ht hm
    simpa only [shootingW,clampReal_eq 0 1 (x t) ⟨(hxin t ht).1.le,(hxin t ht).2.le⟩,clampReal_eq A N (m t) hm] using hmdClip t

theorem shootingF_critical_constant (b m : ℝ) :
    shootingF b (shootingK0 b) m=shootingK0 b := by
  unfold shootingF shootingK0
  ring

end
end ViramelisIV
#print axioms ViramelisIV.clipped_shooting_family_coordinates
#print axioms ViramelisIV.shootingF_critical_constant
