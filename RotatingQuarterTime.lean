module
public import RotatingQuarterAngle

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem rotating_quarter_time_bounds (x y A B : ℝ→ℝ) (s lo hi L : ℝ)
    (hlo : 0<lo) (hs : x s=0 ∧ y s<0)
    (hcx : Continuous x) (hcy : Continuous y)
    (hA : ∀ t≥s, lo≤A t ∧ A t≤hi) (hB : ∀ t≥s, lo≤B t ∧ B t≤hi)
    (hbound : ∀ t≥s, y t≤L)
    (hxd : ∀ t≥s, HasDerivAt x (A t*y t) t)
    (hyd : ∀ t≥s, HasDerivAt y (-B t*x t) t) :
    ∃ T>s, x T<0 ∧ y T=0 ∧
      (∀ t∈Ico s T,y t<0) ∧ (∀ t∈Ioc s T,x t<0) ∧
      lo*(T-s)≤Real.pi/2 ∧ Real.pi/2≤hi*(T-s) := by
  obtain ⟨T,hsT,hxt,hyt,hyneg,hxneg⟩:=rotating_first_quarter x y A B s lo L hlo hs hcx hcy
    (fun t ht=>(hA t ht).1) (fun t ht=>(hB t ht).1) hbound hxd hyd
  let θ:=quarterAngle x y
  let D:=fun t=>(A t*(y t)^2+B t*(x t)^2)/((x t)^2+(y t)^2)
  have hc:=quarter_angle_continuous x y s T hsT hcx hcy hyt hyneg hxneg
  have hd:∀ t∈Ioo s T,HasDerivAt θ (D t) t := by
    intro t ht
    exact quarter_angle_deriv x y A B t (hyneg t ⟨ht.1.le,ht.2⟩) hcy (hxd t ht.1.le) (hyd t ht.1.le)
  have hD:∀ t∈Ioo s T,lo≤D t ∧ D t≤hi := by
    intro t ht
    have hpos:0<(x t)^2+(y t)^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hyneg t ⟨ht.1.le,ht.2⟩).ne)
    have ha:=hA t ht.1.le
    have hb:=hB t ht.1.le
    unfold D
    constructor
    · apply (le_div_iff₀ hpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_right ha.1 (sq_nonneg (y t)),mul_le_mul_of_nonneg_right hb.1 (sq_nonneg (x t))]
    · apply (div_le_iff₀ hpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_right ha.2 (sq_nonneg (y t)),mul_le_mul_of_nonneg_right hb.2 (sq_nonneg (x t))]
  have hθs:θ s=0 := by unfold θ quarterAngle; simp [hs.1,hs.2.ne]
  have hθT:θ T=Real.pi/2 := by unfold θ quarterAngle; simp [hyt]
  have hl:=derivative_nonpositive_endpoint (fun t=>lo*t-θ t) (fun t=>lo-D t) s T hsT
    ((continuous_const.mul continuous_id).continuousOn.sub hc)
    (fun t ht=>by convert ((hasDerivAt_id t).const_mul lo).sub (hd t ht) using 1 <;> first | rfl | simp only [mul_one])
    (fun t ht=>sub_nonpos.mpr (hD t ht).1)
  have hh:=derivative_nonpositive_endpoint (fun t=>θ t-hi*t) (fun t=>D t-hi) s T hsT
    (hc.sub (continuous_const.mul continuous_id).continuousOn)
    (fun t ht=>by convert (hd t ht).sub ((hasDerivAt_id t).const_mul hi) using 1 <;> first | rfl | simp only [mul_one])
    (fun t ht=>sub_nonpos.mpr (hD t ht).2)
  rw [hθs,hθT] at hl hh
  exact ⟨T,hsT,hxt,hyt,hyneg,hxneg,by linarith,by linarith⟩

end
end ViramelisIV
#print axioms ViramelisIV.rotating_quarter_time_bounds
