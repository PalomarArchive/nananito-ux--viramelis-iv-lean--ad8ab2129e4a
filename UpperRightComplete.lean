module
public import WallRule
public import ActiveUpperComplete

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem right_upper_strip_invariant (x m v : ℝ→ℝ) (s a b η k : ℝ)
    (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η) (hd : 0<1/2-k*b)
    (hcx : Continuous x) (hcm : Continuous m) (hs : b<m s)
    (hmd : ∀ u≥s,HasDerivWithinAt m (v u) (Ioi u) u)
    (hactive : ∀ u≥s,a<m u → v u=activeMVel b η k (x u) (m u)) :
    ∀ t≥s,b<m t := by
  intro t ht
  apply positive_crossing_impossible_interval m s t b ht hcm.continuousOn hs
  intro u hu hmu
  have hsu : s<u := lt_of_le_of_ne hu.1 (by intro h; rw [← h] at hmu; linarith)
  have hd' := active_contact_derivative x m v s a b η k u hab hsu hmu hcx hcm hmd hactive
  refine ⟨activeMVel b η k (x u) b,?_,hd'⟩
  unfold activeMVel activeB M
  simp only [sub_self,mul_zero,add_zero]
  exact mul_pos (mul_pos hη (mul_pos hb.1 (sub_pos.mpr hb.2))) hd

theorem upper_full_right_inclusion (x m Bval : ℝ→ℝ) (s q η k c : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc0 : 0<c) (hH : c<height q)
    (hη : 0<η) (hk : k<1/(2*center q))
    (hcx : Continuous x) (hcm : Continuous m) (hs : center q<m s)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (X (x t)*fullF (leftThreshold q) c (m t)) t)
    (hmd : ∀ t≥s,HasDerivWithinAt m (η*M (m t)*Bval t) (Ioi t) t)
    (habove : ∀ t≥s,leftThreshold q<m t → Bval t=activeB (center q) k (x t) (m t)) :
    (k≤1/2 → Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 1)) ∧
    (1/2<k → k≤1/(2*rootU q c) → Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k)))) ∧
    (1/(2*rootU q c)<k → Tendsto x atTop (𝓝 (nullcline (center q) k (rootU q c))) ∧ Tendsto m atTop (𝓝 (rootU q c))) := by
  let a:=leftThreshold q
  let b:=center q
  let H:=height q
  let v:=fun t=>η*M (m t)*Bval t
  have hab : a<b := by unfold a b leftThreshold center; linarith
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have hrel : 2*b=1+a := by unfold a b center leftThreshold; ring
  have hHrel : H=(1-b)^2/2 := by unfold H b height center; ring
  have hd := (active_upper_thresholds q c k hq hq1 hc0 hH hk).1
  have hactive : ∀ t≥s,a<m t → v t=activeMVel b η k (x t) (m t) := by
    intro t ht hma
    simp only [v,activeMVel,habove t ht hma,b]
  have hInv : ∀ t≥s,b<m t := right_upper_strip_invariant x m v s a b η k hab hb hη hd hcx hcm hs hmd hactive
  have hvel : Continuous (fun t=>activeMVel b η k (x t) (m t)) := by unfold activeMVel M activeB; fun_prop
  have hmdfull : ∀ t≥s+1, HasDerivAt m (activeMVel b η k (x t) (m t)) t := by
    intro t ht
    apply right_deriv_continuous_upgrade m (fun u=>activeMVel b η k (x u) (m u)) s t (by linarith) hcm.continuousOn hvel
    intro u hu
    have hh := hmd u hu.le
    change HasDerivWithinAt m (v u) (Ioi u) u at hh
    rw [hactive u hu.le (lt_trans hab (hInv u hu.le))] at hh
    exact hh
  apply active_upper_complete x m (s+1) q η k c hq hq1 hc0 hH hη hk hcm (hInv (s+1) (by linarith))
    (fun t ht=>hstate t (by linarith)) _ hmdfull
  intro t ht
  have hh := hxd t (by linarith)
  rw [fullF_active a b H c (m t) hrel hHrel (lt_trans hab (hInv t (by linarith))).le] at hh
  exact hh

end
end ViramelisIV
#print axioms ViramelisIV.right_upper_strip_invariant
#print axioms ViramelisIV.upper_full_right_inclusion
