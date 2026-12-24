module
public import ACWallBarrier

@[expose] public section


open Set Filter MeasureTheory
namespace ViramelisIV
noncomputable section

theorem ac_x_smooth (a b c k η s : ℝ) (x m B : ℝ→ℝ)
    (hsol : interiorACFilippovAfter a b c k η s x m B) :
    ∀ t>s,HasDerivAt x (X (x t)*fullF a c (m t)) t := by
  intro t ht
  let T:=t+1
  have hT : s<T := by unfold T; linarith
  obtain ⟨hx,hm,hd⟩:=hsol.2 T hT.le
  have hcx : ContinuousOn x (Icc s T) := by simpa only [uIcc_of_le hT.le] using hx.continuousOn
  have hcm : ContinuousOn m (Icc s T) := by simpa only [uIcc_of_le hT.le] using hm.continuousOn
  have hC : ContinuousOn (fun u=>X (x u)*fullF a c (m u)) (Icc s T) := by unfold X fullF fullGain; fun_prop
  have hD : ∀ᵐ u ∂volume,u∈Icc s T → HasDerivAt x (X (x u)*fullF a c (m u)) u := by
    filter_upwards [hd] with u hu; exact fun h=>(hu h).1
  exact ac_rhs_continuous_derivative x _ s T hT hx hC hD t ⟨ht,by unfold T; linarith⟩

theorem ac_x_smooth_above_wall (a b H c k η s : ℝ) (x m B : ℝ→ℝ)
    (hab : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hbound : ∀ t≥s,a≤m t) :
    ∀ t>s,HasDerivAt x (activeXVel b H c (x t) (m t)) t := by
  intro t ht
  have hh:=ac_x_smooth a b c k η s x m B hsol t ht
  rw [fullF_active a b H c (m t) hab hH (hbound t ht.le)] at hh
  exact hh

end
end ViramelisIV
#print axioms ViramelisIV.ac_x_smooth
#print axioms ViramelisIV.ac_x_smooth_above_wall
