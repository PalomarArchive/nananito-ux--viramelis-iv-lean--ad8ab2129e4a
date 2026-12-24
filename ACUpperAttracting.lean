module
public import ACStripInvariant

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_tail_extension_continuous (f : ℝ→ℝ) (s : ℝ)
    (hf : ∀ T≥s,AbsolutelyContinuousOnInterval f s T) :
    Continuous (fun t=>f (max t s)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let T:=max t s+1
  have hT : s<T := by unfold T; linarith [le_max_right t s]
  have ht : t<T := by unfold T; linarith [le_max_left t s]
  have hc : ContinuousOn f (Icc s T) := by simpa only [uIcc_of_le hT.le] using (hf T hT.le).continuousOn
  have hcomp : ContinuousOn (f ∘ fun u=>max u s) (Iio T) := hc.comp
    (continuous_id.max continuous_const).continuousOn (fun u hu=>⟨le_max_right _ _,max_le hu.le hT.le⟩)
  exact (hcomp t ht).continuousAt (Iio_mem_nhds ht)

theorem ac_upper_attracting_complete (x m B : ℝ→ℝ) (s q η k c : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc0 : 0<c) (hH : c<height q)
    (hη : 0<η) (hk : k<1/(2*center q))
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B)
    (hs : center q<m s) :
    (k≤1/2 → Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 1)) ∧
    (1/2<k → k≤1/(2*rootU q c) → Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k)))) ∧
    (1/(2*rootU q c)<k → Tendsto x atTop (𝓝 (nullcline (center q) k (rootU q c))) ∧ Tendsto m atTop (𝓝 (rootU q c))) := by
  let a:=leftThreshold q
  let b:=center q
  let H:=height q
  have hab : a<b := by unfold a b leftThreshold center; linarith
  have hrel : 2*b=1+a := by unfold a b center leftThreshold; ring
  have hHrel : H=(1-b)^2/2 := by unfold H b height center; ring
  have hd := (active_upper_thresholds q c k hq hq1 hc0 hH hk).1
  have hInv := ac_upper_strip_invariant a b c k η s x m B hab hη hd hsol hs
  have hsm := ac_no_wall_smooth x m B s a b H c k η hrel hHrel hsol (fun t ht=>lt_trans hab (hInv t ht))
  let Xp:=fun t=>x (max t s)
  let Mp:=fun t=>m (max t s)
  have hc : Continuous Mp := ac_tail_extension_continuous m s (fun T hT=>(hsol.2 T hT).2.1)
  have hstates : ∀ t≥s+1,(0<Xp t ∧ Xp t<1) ∧ (0<Mp t ∧ Mp t<1) := by
    intro t ht
    have hts : s≤t := by linarith
    simpa only [Xp,Mp,max_eq_left hts] using hsol.1 t hts
  have hxd : ∀ t≥s+1,HasDerivAt Xp (activeXVel b H c (Xp t) (Mp t)) t := by
    intro t ht
    have hts : s<t := by linarith
    have hEq : Xp=ᶠ[𝓝 t] x := by filter_upwards [Ioi_mem_nhds hts] with u hu; simp [Xp,max_eq_left (show s≤u from (show s<u from hu).le)]
    simpa only [Xp,Mp,max_eq_left hts.le] using (hsm t hts).1.congr_of_eventuallyEq hEq
  have hmd : ∀ t≥s+1,HasDerivAt Mp (activeMVel b η k (Xp t) (Mp t)) t := by
    intro t ht
    have hts : s<t := by linarith
    have hEq : Mp=ᶠ[𝓝 t] m := by filter_upwards [Ioi_mem_nhds hts] with u hu; simp [Mp,max_eq_left (show s≤u from (show s<u from hu).le)]
    simpa only [Xp,Mp,max_eq_left hts.le] using (hsm t hts).2.congr_of_eventuallyEq hEq
  have hs' : b<Mp (s+1) := by simpa only [Mp,max_eq_left (show s≤s+1 by linarith)] using hInv (s+1) (by linarith)
  have hh:=active_upper_complete Xp Mp (s+1) q η k c hq hq1 hc0 hH hη hk hc hs' hstates hxd hmd
  have hEqx : Xp=ᶠ[atTop] x := by filter_upwards [eventually_ge_atTop s] with u hu; simp [Xp,max_eq_left hu]
  have hEqm : Mp=ᶠ[atTop] m := by filter_upwards [eventually_ge_atTop s] with u hu; simp [Mp,max_eq_left hu]
  refine ⟨?_,?_,?_⟩
  · intro h
    exact ⟨(hh.1 h).1.congr' hEqx,(hh.1 h).2.congr' hEqm⟩
  · intro h h'
    exact ⟨(hh.2.1 h h').1.congr' hEqx,(hh.2.1 h h').2.congr' hEqm⟩
  · intro h
    exact ⟨(hh.2.2 h).1.congr' hEqx,(hh.2.2 h).2.congr' hEqm⟩

end
end ViramelisIV
#print axioms ViramelisIV.ac_tail_extension_continuous
#print axioms ViramelisIV.ac_upper_attracting_complete
