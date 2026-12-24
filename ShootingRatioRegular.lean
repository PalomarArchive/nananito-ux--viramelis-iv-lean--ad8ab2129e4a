module
public import SaddleAncientGraph
public import ShootingSaddleRatioLimit

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem shooting_ratio_regular_derivative (x m : ℝ→ℝ) (t b k n H c η : ℝ)
    (hn : n≠b) (hm : m t≠b) (hx : 0<x t ∧ x t<1) (hFn : shootingF b k n=1)
    (hg : 0<shootingG b H c η (m t))
    (hxd : HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : HasDerivAt m (shootingW b k x m t) t) :
    HasDerivAt (fun z=>(n-m z)/(1-x z))
      (-(x t*shootingG b H c η (m t))*saddleRegularField b n H c k η (1-x t) ((n-m t)/(1-x t))) t := by
  have hh:=shooting_saddle_ratio_derivative x m t b k n H c η hn hm hx.2.ne hFn hxd hmd
  convert hh using 1
  unfold saddleRegularField saddleNumerator saddleDenominator
  have he : n-(1-x t)*((n-m t)/(1-x t))=m t := by field_simp [sub_ne_zero.mpr hx.2.ne']; ring
  rw [he,show 1-(1-x t)=x t by ring]
  field_simp [hx.1.ne',hg.ne',sub_ne_zero.mpr hx.2.ne']
  ring

theorem shooting_log_height_derivative (x : ℝ→ℝ) (t ε g : ℝ)
    (hε : 0<ε) (hx : 0<x t ∧ x t<1)
    (hxd : HasDerivAt x (X (x t)*g) t) :
    HasDerivAt (fun u=>Real.log ((1-x u)/ε)) (-(x t*g)) t := by
  have hh := (Real.hasDerivAt_log (div_pos (sub_pos.mpr hx.2) hε).ne').comp t ((hxd.const_sub 1).div_const ε)
  convert hh using 1
  · rfl
  · unfold X
    field_simp [sub_ne_zero.mpr hx.2.ne',hε.ne']

end
end ViramelisIV
#print axioms ViramelisIV.shooting_ratio_regular_derivative
#print axioms ViramelisIV.shooting_log_height_derivative
