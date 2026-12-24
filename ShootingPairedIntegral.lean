module
public import ShootingCompactInverse

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_integral_substitute (x v A : ℝ→ℝ) (s t : ℝ)
    (hst : s≤t) (hcx : ContinuousOn x (Icc s t)) (hcv : ContinuousOn v (Icc s t))
    (hxd : ∀ u∈Icc s t,HasDerivAt x (v u) u) (hA : Continuous A) :
    (∫ u in s..t,A (x u)*v u) = ∫ y in x s..x t,A y := by
  let G:=fun y=>∫ z in 0..y,A z
  have hG : ∀ y,HasDerivAt G (A y) y := fun y=>
    intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable 0 y)
      hA.stronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  have hd : ∀ u∈uIcc s t,HasDerivAt (G∘x) (A (x u)*v u) u := by
    intro u hu
    exact (hG (x u)).comp u (hxd u (by rwa [uIcc_of_le hst] at hu))
  have hi : IntervalIntegrable (fun u=>A (x u)*v u) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact (hA.comp_continuousOn hcx).mul hcv
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hh' := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hA.intervalIntegrable 0 (x s)) (hA.intervalIntegrable (x s) (x t))
  change (∫ u in s..t,A (x u)*v u)=G (x t)-G (x s) at hh
  unfold G at hh
  linarith

theorem shooting_paired_integral_positive (x v f : ℝ→ℝ) (s T R : ℝ)
    (hs : s<T) (hR : T<R) (hreturn : x R=x s)
    (hcx : ContinuousOn x (Icc s R)) (hcv : ContinuousOn v (Icc s R))
    (hcf : ContinuousOn f (Icc s R))
    (hxd : ∀ t∈Icc s R,HasDerivAt x (v t) t)
    (hanti : StrictAntiOn x (Icc s T)) (hmono : StrictMonoOn x (Icc T R))
    (hpair : ∀ u∈Ioo s T,∀ w∈Ioo T R,x u=x w → f u<f w) :
    0<∫ t in s..R,f t*v t := by
  have hsub1 : Icc s T⊆Icc s R := Icc_subset_Icc_right hR.le
  have hsub2 : Icc T R⊆Icc s R := Icc_subset_Icc_left hs.le
  obtain ⟨rm,hcrm,hrm,hrmL,hrmR⟩ := compact_decreasing_inverse x s T hs.le (hcx.mono hsub1) hanti
  obtain ⟨rp,hcrp,hrp,hrpL,hrpR⟩ := compact_increasing_inverse x T R hR.le (hcx.mono hsub2) hmono
  let fm:=f∘rm
  let fp:=f∘rp
  have hfm : Continuous fm := hcf.comp_continuous hcrm (fun y=>hsub1 (hrm y))
  have hfp : Continuous fp := hcf.comp_continuous hcrp (fun y=>hsub2 (hrp y))
  have hm := shooting_integral_substitute x v fm s T hs.le (hcx.mono hsub1) (hcv.mono hsub1)
    (fun t ht=>hxd t (hsub1 ht)) hfm
  have hp := shooting_integral_substitute x v fp T R hR.le (hcx.mono hsub2) (hcv.mono hsub2)
    (fun t ht=>hxd t (hsub2 ht)) hfp
  have he1 : (∫ t in s..T,f t*v t)=(∫ t in s..T,fm (x t)*v t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.le] at ht
    change f t*v t=f (rm (x t))*v t
    rw [hrmL t ht]
  have he2 : (∫ t in T..R,f t*v t)=(∫ t in T..R,fp (x t)*v t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hR.le] at ht
    change f t*v t=f (rp (x t))*v t
    rw [hrpL t ht]
  have horder : x T<x s := hanti ⟨le_rfl,hs.le⟩ ⟨hs.le,le_rfl⟩ hs
  have hdiff : ∀ y∈Ioo (x T) (x s),0<fp y-fm y := by
    intro y hy
    have hym : x (rm y)=y := hrmR y (Ioo_subset_Icc_self hy)
    have hyp : x (rp y)=y := hrpR y (by rw [hreturn]; exact Ioo_subset_Icc_self hy)
    have hm' : rm y∈Ioo s T := by
      have hh:=hrm y
      exact ⟨lt_of_le_of_ne hh.1 (by intro h; rw [←h] at hym; exact hy.2.ne' hym),
        lt_of_le_of_ne hh.2 (by intro h; rw [h] at hym; exact hy.1.ne hym)⟩
    have hp' : rp y∈Ioo T R := by
      have hh:=hrp y
      exact ⟨lt_of_le_of_ne hh.1 (by intro h; rw [←h] at hyp; exact hy.1.ne hyp),
        lt_of_le_of_ne hh.2 (by intro h; rw [h,hreturn] at hyp; exact hy.2.ne' hyp)⟩
    exact sub_pos.mpr (hpair (rm y) hm' (rp y) hp' (hym.trans hyp.symm))
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on ((hfp.sub hfm).intervalIntegrable (x T) (x s)) hdiff horder
  change 0<∫ y in x T..x s,fp y-fm y at hpos
  rw [intervalIntegral.integral_sub (hfp.intervalIntegrable _ _) (hfm.intervalIntegrable _ _)] at hpos
  rw [intervalIntegral.integral_symm (a:=x T) (b:=x s)] at hm
  rw [hreturn] at hp
  have hi1 : IntervalIntegrable (fun t=>f t*v t) volume s T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.le]
    exact (hcf.mono hsub1).mul (hcv.mono hsub1)
  have hi2 : IntervalIntegrable (fun t=>f t*v t) volume T R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR.le]
    exact (hcf.mono hsub2).mul (hcv.mono hsub2)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  linarith
end
end ViramelisIV
#print axioms ViramelisIV.shooting_integral_substitute
#print axioms ViramelisIV.shooting_paired_integral_positive
