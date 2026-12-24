module
public import PeriodicPhysicalPhase
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def gluePhysical (f g : ℝ→ℝ) (U t : ℝ) : ℝ := if U≤t then g (t-U) else f t

theorem glue_physical_continuous (f g : ℝ→ℝ) (U : ℝ)
    (hf : Continuous f) (hg : Continuous g) (he : g 0=f U) :
    Continuous (gluePhysical f g U) := by
  unfold gluePhysical
  have hh : Continuous (fun t=>g (t-U)) := hg.comp (continuous_id.sub continuous_const)
  exact hh.if_le hf continuous_const continuous_id (fun t ht=>by rw [←ht,sub_self,he])

theorem glue_physical_left_right_derivative (f g : ℝ→ℝ) (U t v : ℝ)
    (ht : t<U) (hd : HasDerivAt f v t) :
    HasDerivWithinAt (gluePhysical f g U) v (Ioi t) t := by
  have hh : (gluePhysical f g U)=ᶠ[𝓝[>] t] f := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with u hu
    exact ite_eq_right (not_le_of_gt hu)
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq hh (by simp only [gluePhysical,ite_eq_right (not_le_of_gt ht)])

theorem glue_physical_right_derivative (f g : ℝ→ℝ) (U t v : ℝ)
    (ht : U≤t) (hd : HasDerivAt g v (t-U)) :
    HasDerivWithinAt (gluePhysical f g U) v (Ioi t) t := by
  have hh : HasDerivAt (fun u=>g (u-U)) v t := by
    have hi : HasDerivAt (fun u:ℝ=>u-U) 1 t := (hasDerivAt_id t).sub_const U
    convert hd.comp t hi using 1
    · rfl
    · ring
  have he : (gluePhysical f g U)=ᶠ[𝓝[>] t] (fun u=>g (u-U)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact ite_eq_left (le_trans ht (le_of_lt hu))
  exact hh.hasDerivWithinAt.congr_of_eventuallyEq he (by simp only [gluePhysical,ite_eq_left ht])

end
end ViramelisIV
#print axioms ViramelisIV.glue_physical_continuous
#print axioms ViramelisIV.glue_physical_left_right_derivative
#print axioms ViramelisIV.glue_physical_right_derivative
