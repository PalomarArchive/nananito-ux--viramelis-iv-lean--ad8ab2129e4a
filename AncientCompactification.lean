module
public import WeightedODEFixedPoint
public import AncientEquilibriumLimit
public import JointAncientTimeLipschitz

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

def ancientCompactify (y : ℝ→ℝ) (y0 v : ℝ) : ℝ :=
  if v≤0 then y0 else y (Real.log v-1)

theorem ancient_compactify_continuousOn (y : ℝ→ℝ) (y0 : ℝ)
    (hy : ∀ t<0,ContinuousAt y t) (hlim : Tendsto y atBot (𝓝 y0)) :
    ContinuousOn (ancientCompactify y y0) (Icc 0 1) := by
  intro v hv
  rcases hv.1.eq_or_lt with he|hv0
  · rw [←he]
    apply Metric.continuousWithinAt_iff.mpr
    intro e he
    obtain ⟨S,hS⟩:=eventually_atBot.mp (Metric.tendsto_nhds.mp hlim e he)
    refine ⟨Real.exp (S+1),Real.exp_pos _,?_⟩
    intro u hu hdist
    unfold ancientCompactify
    simp only [le_refl,ite_true]
    by_cases h : u≤0
    · simp [h,he]
    · have hpos : 0<u := lt_of_not_ge h
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hu.1] at hdist
      have hh := Real.log_lt_log hpos hdist
      rw [Real.log_exp] at hh
      rw [ite_eq_right h]
      exact hS (Real.log u-1) (by linarith)
  · have ht : Real.log v-1<0 := by
      have hh := Real.log_nonpos hv0.le hv.2
      linarith
    have hcl : ContinuousAt (fun u:ℝ=>Real.log u-1) v := (Real.continuousAt_log hv0.ne').sub continuousAt_const
    have hc : ContinuousAt (fun u:ℝ=>y (Real.log u-1)) v := (hy _ ht).comp' (f:=fun u:ℝ=>Real.log u-1) hcl
    have he : ancientCompactify y y0 =ᶠ[𝓝 v] (fun u=>y (Real.log u-1)) := by
      filter_upwards [Ioi_mem_nhds hv0] with u hu
      exact ite_eq_right (not_le_of_gt hu)
    exact (hc.congr he.symm).continuousWithinAt

def ancientCompactMap (y : ℝ→ℝ) (y0 : ℝ)
    (hy : ∀ t<0,ContinuousAt y t) (hlim : Tendsto y atBot (𝓝 y0)) :
    C(SmoothUnitInterval,ℝ) :=
  ⟨fun v=>ancientCompactify y y0 v, (ancient_compactify_continuousOn y y0 hy hlim).domRestrict⟩

theorem ancient_compactify_derivative (y : ℝ→ℝ) (y0 v w : ℝ) (hv : 0<v)
    (hd : HasDerivAt y w (Real.log v-1)) :
    HasDerivAt (ancientCompactify y y0) (w/v) v := by
  have hh := hd.comp v ((Real.hasDerivAt_log hv.ne').sub_const 1)
  have he : ancientCompactify y y0 =ᶠ[𝓝 v] (fun u=>y (Real.log u-1)) := by
    filter_upwards [Ioi_mem_nhds hv] with u hu
    exact ite_eq_right (not_le_of_gt hu)
  have h' := hh.congr_of_eventuallyEq he
  convert h' using 1
  ring

theorem ancient_compactify_box (y : ℝ→ℝ) (y0 a b : ℝ)
    (hy : ∀ t<0,y t∈Icc a b) (h0 : y0∈Icc a b) :
    ∀ v∈Icc (0:ℝ) 1,ancientCompactify y y0 v∈Icc a b := by
  intro v hv
  by_cases h : v≤0
  · simpa [ancientCompactify,h] using h0
  · unfold ancientCompactify
    rw [ite_eq_right h]
    apply hy
    linarith [Real.log_nonpos (le_of_lt (lt_of_not_ge h)) hv.2]

theorem ancient_compactify_dist_bound (y z : ℝ→ℝ) (y0 z0 L : ℝ)
    (hy : Tendsto y atBot (𝓝 y0)) (hz : Tendsto z atBot (𝓝 z0))
    (hLip : ∀ t<0,|y t-z t|≤L) :
    ∀ v∈Icc (0:ℝ) 1,|ancientCompactify y y0 v-ancientCompactify z z0 v|≤L := by
  intro v hv
  by_cases h : v≤0
  · unfold ancientCompactify
    rw [ite_eq_left h,ite_eq_left h]
    apply le_of_tendsto ((hy.sub hz).abs)
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht using hLip t ht
  · unfold ancientCompactify
    rw [ite_eq_right h,ite_eq_right h]
    apply hLip
    linarith [Real.log_nonpos (le_of_lt (lt_of_not_ge h)) hv.2]

end
end ViramelisIV
#print axioms ViramelisIV.ancient_compactify_continuousOn
#print axioms ViramelisIV.ancient_compactify_derivative
#print axioms ViramelisIV.ancient_compactify_box
#print axioms ViramelisIV.ancient_compactify_dist_bound
