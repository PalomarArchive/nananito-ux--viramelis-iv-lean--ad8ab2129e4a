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

def ancientCompactifyAt (y : ℝ→ℝ) (y0 T v : ℝ) : ℝ :=
  if v≤0 then y0 else y (Real.log v+T)

theorem ancient_compactify_at_continuousOn (y : ℝ→ℝ) (y0 T : ℝ) (hT : T<0)
    (hy : ∀ t<0,ContinuousAt y t) (hlim : Tendsto y atBot (𝓝 y0)) :
    ContinuousOn (ancientCompactifyAt y y0 T) (Icc 0 1) := by
  intro v hv
  rcases hv.1.eq_or_lt with he|hv0
  · rw [←he]
    apply Metric.continuousWithinAt_iff.mpr
    intro e he
    obtain ⟨S,hS⟩:=eventually_atBot.mp (Metric.tendsto_nhds.mp hlim e he)
    refine ⟨Real.exp (S-T),Real.exp_pos _,?_⟩
    intro u hu hdist
    unfold ancientCompactifyAt
    simp only [le_refl,ite_true]
    by_cases h : u≤0
    · simp [h,he]
    · have hpos : 0<u := lt_of_not_ge h
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hu.1] at hdist
      have hh := Real.log_lt_log hpos hdist
      rw [Real.log_exp] at hh
      rw [ite_eq_right h]
      exact hS (Real.log u+T) (by linarith)
  · have ht : Real.log v+T<0 := by
      have hh := Real.log_nonpos hv0.le hv.2
      linarith
    have hcl : ContinuousAt (fun u:ℝ=>Real.log u+T) v := (Real.continuousAt_log hv0.ne').add continuousAt_const
    have hc : ContinuousAt (fun u:ℝ=>y (Real.log u+T)) v := (hy _ ht).comp' (f:=fun u:ℝ=>Real.log u+T) hcl
    have he : ancientCompactifyAt y y0 T =ᶠ[𝓝 v] (fun u=>y (Real.log u+T)) := by
      filter_upwards [Ioi_mem_nhds hv0] with u hu
      exact ite_eq_right (not_le_of_gt hu)
    exact (hc.congr he.symm).continuousWithinAt

def ancientCompactMapAt (y : ℝ→ℝ) (y0 T : ℝ) (hT:T<0)
    (hy : ∀ t<0,ContinuousAt y t) (hlim : Tendsto y atBot (𝓝 y0)) :
    C(SmoothUnitInterval,ℝ) :=
  ⟨fun v=>ancientCompactifyAt y y0 T v, (ancient_compactify_at_continuousOn y y0 T hT hy hlim).domRestrict⟩

theorem ancient_compactify_at_derivative (y : ℝ→ℝ) (y0 T v w : ℝ) (hv : 0<v)
    (hd : HasDerivAt y w (Real.log v+T)) :
    HasDerivAt (ancientCompactifyAt y y0 T) (w/v) v := by
  have hh := hd.comp v ((Real.hasDerivAt_log hv.ne').add_const T)
  have he : ancientCompactifyAt y y0 T =ᶠ[𝓝 v] (fun u=>y (Real.log u+T)) := by
    filter_upwards [Ioi_mem_nhds hv] with u hu
    exact ite_eq_right (not_le_of_gt hu)
  have h' := hh.congr_of_eventuallyEq he
  convert h' using 1
  ring

theorem ancient_compactify_at_box (y : ℝ→ℝ) (y0 a b T : ℝ) (hT:T<0)
    (hy : ∀ t<0,y t∈Icc a b) (h0 : y0∈Icc a b) :
    ∀ v∈Icc (0:ℝ) 1,ancientCompactifyAt y y0 T v∈Icc a b := by
  intro v hv
  by_cases h : v≤0
  · simpa [ancientCompactifyAt,h] using h0
  · unfold ancientCompactifyAt
    rw [ite_eq_right h]
    apply hy
    linarith [Real.log_nonpos (le_of_lt (lt_of_not_ge h)) hv.2]

theorem ancient_compactify_at_dist_bound (y z : ℝ→ℝ) (y0 z0 L T : ℝ) (hT:T<0)
    (hy : Tendsto y atBot (𝓝 y0)) (hz : Tendsto z atBot (𝓝 z0))
    (hLip : ∀ t<0,|y t-z t|≤L) :
    ∀ v∈Icc (0:ℝ) 1,|ancientCompactifyAt y y0 T v-ancientCompactifyAt z z0 T v|≤L := by
  intro v hv
  by_cases h : v≤0
  · unfold ancientCompactifyAt
    rw [ite_eq_left h,ite_eq_left h]
    apply le_of_tendsto ((hy.sub hz).abs)
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht using hLip t ht
  · unfold ancientCompactifyAt
    rw [ite_eq_right h,ite_eq_right h]
    apply hLip
    linarith [Real.log_nonpos (le_of_lt (lt_of_not_ge h)) hv.2]

end
end ViramelisIV
#print axioms ViramelisIV.ancient_compactify_at_continuousOn
#print axioms ViramelisIV.ancient_compactify_at_derivative
#print axioms ViramelisIV.ancient_compactify_at_box
#print axioms ViramelisIV.ancient_compactify_at_dist_bound
