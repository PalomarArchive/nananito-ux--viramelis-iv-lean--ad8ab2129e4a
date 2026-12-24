module
public import RotatingFirstQuarter

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

def quarterAngle (x y:ℝ→ℝ) (t:ℝ) : ℝ :=
  if y t=0 then Real.pi/2 else Real.arctan (x t/y t)

theorem quarter_angle_continuous (x y:ℝ→ℝ) (s T:ℝ)
    (hsT:s<T) (hcx:Continuous x) (hcy:Continuous y)
    (hyt:y T=0) (hyneg:∀ t∈Ico s T,y t<0)
    (hxneg:∀ t∈Ioc s T,x t<0) :
    ContinuousOn (quarterAngle x y) (Icc s T) := by
  intro t ht
  rcases ht.2.eq_or_lt with he|hlt
  · subst t
    have hxT:x T<0 := hxneg T ⟨hsT,le_rfl⟩
    have hc:ContinuousAt (fun u=>Real.pi/2-Real.arctan (y u/x u)) T :=
      continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp (hcy.continuousAt.div hcx.continuousAt hxT.ne))
    apply hc.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hsT)] with u hu hus
      rcases hu.2.eq_or_lt with hu'|hu'
      · subst u; simp [quarterAngle,hyt]
      · have hx:=hxneg u ⟨hus,hu.2⟩
        have hy:=hyneg u ⟨hu.1,hu'⟩
        unfold quarterAngle
        rw [ite_eq_right hy.ne]
        have hrec: (y u/x u)⁻¹=x u/y u := by field_simp [hx.ne,hy.ne]
        rw [←hrec,Real.arctan_inv_of_pos (div_pos_of_neg_of_neg hy hx)]
    · simp [quarterAngle,hyt]
  · have hy:=hyneg t ⟨ht.1,hlt⟩
    have hc:ContinuousAt (fun u=>Real.arctan (x u/y u)) t :=
      Real.continuous_arctan.continuousAt.comp (hcx.continuousAt.div hcy.continuousAt hy.ne)
    apply hc.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [nhdsWithin_le_nhds (hcy.continuousAt (Iio_mem_nhds hy))] with u hu
      exact ite_eq_right hu.ne
    · exact ite_eq_right hy.ne

theorem quarter_angle_deriv (x y A B:ℝ→ℝ) (t:ℝ)
    (hy:y t<0) (hcy:Continuous y)
    (hxd:HasDerivAt x (A t*y t) t) (hyd:HasDerivAt y (-B t*x t) t) :
    HasDerivAt (quarterAngle x y) ((A t*(y t)^2+B t*(x t)^2)/((x t)^2+(y t)^2)) t := by
  have hh:=(hxd.div hyd hy.ne).arctan
  have hD:0<(x t)^2+(y t)^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy.ne)
  have he: 1+(x t/y t)^2≠0 := by positivity
  have hh' : HasDerivAt (fun u=>Real.arctan (x u/y u)) ((A t*(y t)^2+B t*(x t)^2)/((x t)^2+(y t)^2)) t := by
    convert hh using 1
    change (A t*(y t)^2+B t*(x t)^2)/((x t)^2+(y t)^2) = 1/(1+(x t/y t)^2)*((A t*y t*y t-x t*(-B t*x t))/(y t)^2)
    field_simp [hy.ne,hD.ne',he,show (y t)^2+(x t)^2≠0 by linarith]
    ring
  exact hh'.congr_of_eventuallyEq (by
    filter_upwards [hcy.continuousAt (Iio_mem_nhds hy)] with u hu
    exact ite_eq_right hu.ne)

end
end ViramelisIV
#print axioms ViramelisIV.quarter_angle_continuous
#print axioms ViramelisIV.quarter_angle_deriv
