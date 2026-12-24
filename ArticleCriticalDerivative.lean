module
public import CriticalDerivativeSqueeze

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 3000000

theorem article_critical_cost_derivative (q c η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η) :
    let a:=leftThreshold q
    let b:=center q
    let H:=height q
    let k:=shootingCriticalParameter q c η
    ∃ (x m E : ℝ→ℝ) (Ik Ic : ℝ),
      (m 0=a ∧ x 0=shootingF b k a) ∧
      (∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a (shootingN a k)) ∧
      (∀ t>0,m t∈Ioo a (shootingN a k)) ∧
      (∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (shootingW b k x m t) t) ∧
      Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN a k)) ∧
      E 0=1 ∧ (∀ t,0<E t) ∧
      (∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t) ∧ 0<Ik ∧ 0<Ic ∧
      Tendsto (fun t=>∫ u in 0..t,E u*shootingH b (m u)*shootingG b H c η (m u)) atTop (𝓝 Ik) ∧
      Tendsto (fun t=>∫ u in 0..t,E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) atTop (𝓝 Ic) ∧
      HasDerivAt (fun z=>shootingCriticalParameter q z η) (Ic/Ik) c := by
  let a:=leftThreshold q
  let b:=center q
  let l:=rootL q c
  let H:=height q
  let k:=shootingCriticalParameter q c η
  let ell:=fun p=>rootL q (c+p)
  let K:=fun p=>shootingCriticalParameter q (c+p) η
  obtain ⟨hl1,hl2,_,_⟩ := roots_order q c hq hq1.le hc hH
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have ha : 0<a ∧ a<l := ⟨by unfold a leftThreshold; linarith,hl1⟩
  have hl : l<b := hl2
  have hab : 2*b=1+a := by unfold a b center leftThreshold; ring
  have hf : activeF b H c l=0 := (root_zero q c hH.le).1
  have hcrit0 : criticalConnectionAt a b l H c η k := (shooting_critical_parameter_spec q c η hq hq1 hc hH hη).1
  obtain ⟨hk,x,m,hcx,hcm,hstart,hxin,hinside,hxd,hmd,hw,hxlim,hmlim⟩ := hcrit0
  have geom := shooting_parameter_geometry a b l k ha hl hb.2 hab hk
  have hln : l<shootingN a k := geom.2.2.2.2.2.1
  have hnB : shootingN a k<b := geom.2.2.2.2.2.2.1
  have hk1 : k<1 := geom.2.2.2.1
  have hstate (t : ℝ) (ht : 0≤t) : (0<x t ∧ x t<1) ∧ m t∈Icc a (shootingN a k) := by
    refine ⟨hxin t ht,?_⟩
    rcases eq_or_lt_of_le ht with h|h
    · rw [←h,hstart.1]; exact ⟨le_rfl,(lt_trans ha.2 hln).le⟩
    · exact Ioo_subset_Icc_self (hinside t h)
  obtain ⟨E,Ik,Ic,hE0,hEp,hEd,hIk,hIc,hIkL,hIcL⟩ := shooting_connection_integrals_positive x m a b l H c k η hb ha hl hab
    hη hf hk hcx hcm hstart hxin hinside hxd hmd hw hxlim hmlim
  have hElim := shooting_factor_decay E m 0 b k hb.1 hk.2
    (fun t ht=>⟨hEp t,le_trans ha.1.le (hstate t ht).2.1,lt_of_le_of_lt (hstate t ht).2.2 hnB⟩) hEd
  have hM (t : ℝ) (ht : 0≤t) : 0<m t ∧ m t<b :=
    ⟨lt_of_lt_of_le ha.1 (hstate t ht).2.1,lt_of_le_of_lt (hstate t ht).2.2 hnB⟩
  have hIf (t : ℝ) (ht : 0≤t) : IntervalIntegrable (fun u=>E u*shootingH b (m u)*shootingG b H c η (m u)) volume 0 t := by
    have hEc : ContinuousOn E (Icc 0 t) := fun u hu=>(hEd u hu.1).continuousAt.continuousWithinAt
    have hHc : ContinuousOn (fun u=>shootingH b (m u)) (Icc 0 t) := fun u hu=>
      ((shootingH_derivative b (m u) (hM u hu.1).2.ne).continuousAt.comp hcm.continuousAt).continuousWithinAt
    have hGc : ContinuousOn (fun u=>shootingG b H c η (m u)) (Icc 0 t) := fun u hu=>
      ((shootingG_height_differentiable b H c η (m u) hb (hM u hu.1) hη).continuousAt.comp hcm.continuousAt).continuousWithinAt
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (hEc.mul hHc).mul hGc
  have hIg (t : ℝ) (ht : 0≤t) : IntervalIntegrable (fun u=>E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) volume 0 t := by
    have hEc : ContinuousOn E (Icc 0 t) := fun u hu=>(hEd u hu.1).continuousAt.continuousWithinAt
    have hFc : ContinuousOn (fun u=>shootingF b k (m u)) (Icc 0 t) := fun u hu=>
      ((shootingF_derivative b k (m u) (hM u hu.1).2.ne).continuousAt.comp hcm.continuousAt).continuousWithinAt
    have hden : ContinuousOn (fun u=>η*M (m u)*(b-m u)) (Icc 0 t) := by unfold M; fun_prop
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (hEc.mul (hFc.sub hcx.continuousOn)).div hden (fun u hu=>by
      unfold M
      exact (mul_pos (mul_pos hη (mul_pos (hM u hu.1).1 (sub_pos.mpr (lt_trans (hM u hu.1).2 hb.2))))
        (sub_pos.mpr (hM u hu.1).2)).ne')
  let R:=min c (H-c)
  have hR : 0<R := lt_min hc (sub_pos.mpr hH)
  have hRgood (p : ℝ) (hp : |p|<R) : 0<c+p ∧ c+p<H := by
    have hh := abs_lt.mp hp
    constructor <;> linarith [min_le_left c (H-c),min_le_right c (H-c)]
  have hell : ContinuousAt ell 0 := by unfold ell rootL; fun_prop
  have hell0 : ell 0=l := by simp [ell,l]
  have hK0 : K 0=k := by simp [K,k]
  have hdir (κ : ℝ) : ∃ δ>0,∀ p,|p|<δ →
      (0<(κ*Ik-Ic)*p → K p<k+κ*p) ∧ ((κ*Ik-Ic)*p<0 → k+κ*p<K p) := by
    have hh := directional_critical_side_from_sensitivity ell K x m E a b l H c k η κ 1 Ik Ic R hb ha ⟨hln,hnB⟩ hab hk hk1
      hη hf hell hell0 hR
      (fun p hp=>by simpa only [one_mul,K,ell,a,b,H] using (shooting_critical_parameter_spec q (c+p) η hq hq1 (hRgood p hp).1 (hRgood p hp).2 hη).1)
      (fun p hp=>by simpa only [one_mul,ell,b,H] using (root_zero q (c+p) (hRgood p hp).2.le).1)
      hcx hcm ⟨hstart.2,hstart.1⟩ hstate hinside hxd hmd hw hxlim hmlim hEp hEd hElim hIf hIg hIkL hIcL
    simpa only [one_mul] using hh
  have hder := derivative_from_directional_brackets K k Ik Ic hK0 hIk hdir
  have hfinal : HasDerivAt (fun z=>shootingCriticalParameter q z η) (Ic/Ik) c := by
    let g : ℝ→ℝ := fun t=>t-c
    have hg : HasDerivAt g 1 c := (hasDerivAt_id c).sub_const c
    have hder' : HasDerivAt K (Ic/Ik) (g c) := by simpa only [g,sub_self] using hder
    have he := hder'.comp c hg
    convert he using 1
    · funext t
      change shootingCriticalParameter q t η=shootingCriticalParameter q (c+(t-c)) η
      congr 1
      ring
    · ring
  exact ⟨x,m,E,Ik,Ic,hstart,hstate,hinside,hxd,hmd,hxlim,hmlim,hE0,hEp,hEd,hIk,hIc,hIkL,hIcL,hfinal⟩

end
end ViramelisIV
#print axioms ViramelisIV.article_critical_cost_derivative