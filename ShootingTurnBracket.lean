module
public import ShootingTurnBelow

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem critical_shooting_turn_bracket (x m : ℝ→ℝ) (T A N a b l H c η : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A) (hNb : N<b) (ha : a<l) (hl : 0<l ∧ l<b)
    (hη : 0<η) (hf : activeF b H c l=0) (hT : 0<T)
    (hreturn : x T=shootingK0 b ∧ m T=a)
    (hcm : Continuous m) (hxin : ∀ t≥0,0<x t ∧ x t<1)
    (hinside : ∀ t≥0,m t∈Ioo A N)
    (hxd : ∀ t≥0,m t∈Icc A N → HasDerivAt x (X (x t)*shootingG b H c η (m t)) t) :
    ∃ U V, 0<U ∧ U<T ∧ T<V ∧
      (∀ t∈Icc U V,m t<l) ∧ shootingW b (shootingK0 b) x m U<0 ∧
      0<shootingW b (shootingK0 b) x m V := by
  have hn : ∀ᶠ t in 𝓝 T,m t<l := hcm.continuousAt (Iio_mem_nhds (by rw [hreturn.2]; exact ha))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hn
  let d:=min (ε/2) (T/2)
  have hd : 0<d := lt_min (div_pos hε (by norm_num)) (div_pos hT (by norm_num))
  let U:=T-d
  let V:=T+d
  have hU : 0<U ∧ U<T := by unfold U; constructor <;> linarith [min_le_right (ε/2) (T/2)]
  have hV : T<V := by unfold V; linarith
  have hml : ∀ t∈Icc U V,m t<l := by
    intro t ht
    apply hball
    rw [Metric.mem_ball,Real.dist_eq]
    exact abs_lt.mpr ⟨by unfold U at ht; linarith [ht.1,min_le_left (ε/2) (T/2)],by unfold V at ht; linarith [ht.2,min_le_left (ε/2) (T/2)]⟩
  let w:=fun t=>shootingK0 b-x t
  let w':=fun t=>-(X (x t)*shootingG b H c η (m t))
  have hwd : ∀ t∈Icc U V,HasDerivAt w (w' t) t := by
    intro t ht
    have ht0 : 0≤t := le_trans hU.1.le ht.1
    exact (hxd t ht0 (Ioo_subset_Icc_self (hinside t ht0))).const_sub _
  have hwpos : ∀ t∈Icc U V,0<w' t := by
    intro t ht
    have ht0 : 0≤t := le_trans hU.1.le ht.1
    have hh := hinside t ht0
    have hx := hxin t ht0
    have hX : 0<X (x t) := mul_pos hx.1 (sub_pos.mpr hx.2)
    have hg := (shooting_g_sign b H c η (m t) l hb hη ⟨lt_trans hA hh.1,lt_trans hh.2 hNb⟩ hl hf).1.mpr (hml t ht)
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hX hg)
  have h1 := derivative_positive_endpoint w w' U T hU.2
    (fun t ht=>(hwd t ⟨ht.1,le_trans ht.2 hV.le⟩).continuousAt.continuousWithinAt)
    (fun t ht=>hwd t ⟨ht.1.le,le_trans ht.2.le hV.le⟩)
    (fun t ht=>hwpos t ⟨ht.1.le,le_trans ht.2.le hV.le⟩)
  have h2 := derivative_positive_endpoint w w' T V hV
    (fun t ht=>(hwd t ⟨le_trans hU.2.le ht.1,ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht=>hwd t ⟨le_trans hU.2.le ht.1.le,ht.2.le⟩)
    (fun t ht=>hwpos t ⟨le_trans hU.2.le ht.1.le,ht.2.le⟩)
  have hzero : w T=0 := by unfold w; rw [hreturn.1,sub_self]
  refine ⟨U,V,hU.1,hU.2,hV,hml,?_,?_⟩
  · unfold shootingW
    rw [shootingF_critical_constant]
    exact hzero ▸ h1
  · unfold shootingW
    rw [shootingF_critical_constant]
    exact hzero ▸ h2

end
end ViramelisIV
#print axioms ViramelisIV.critical_shooting_turn_bracket
