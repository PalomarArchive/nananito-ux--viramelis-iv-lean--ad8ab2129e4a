module
public import ShootingTimePairSign
public import ShootingPairedIntegral
public import ShootingCurvatureIntegralExists
public import ShootingVariationalPartials

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_curvature_integral_strict_positive (x m E : ℝ→ℝ) (a b l n H c k η Ik : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b) (hk : k<shootingK0 b)
    (hK : 1/2<shootingK0 b) (hs : 1/2<x 0 ∧ x 0<1) (hη : 0<η) (hf : activeF b H c l=0)
    (hcx : Continuous x) (hcm : Continuous m)
    (hstart : m 0=a) (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a n)
    (hxd : ∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (shootingW b k x m t) t)
    (hw : ∀ t>0,0<shootingW b k x m t)
    (hEpos : ∀ t≥0,0<E t)
    (hEd : ∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t)
    (hxlim : Tendsto x atTop (𝓝 1)) (hmlim : Tendsto m atTop (𝓝 n))
    (hlim : Tendsto (fun t=>∫ u in 0..t,E u*shootingH b (m u)*shootingG b H c η (m u)) atTop (𝓝 Ik))
    (hcancel : Tendsto (fun t=>∫ u in 0..t,E u*X (x u)*shootingG b H c η (m u)) atTop (𝓝 0)) :
    0<Ik := by
  obtain ⟨T,R,hT,hTR,hTl,hRx,hmmono,hanti,hmono⟩ :=
    shooting_connection_two_branches x m a b l n H c k η hb ha hl hη hf hcx hcm hstart hstate hxd hmd hw hxlim hmlim
  let lam:=shootingH b l/X (x 0)
  let A:=fun t=>E t*(shootingH b (m t)-lam*X (x t))
  let v:=fun t=>X (x t)*shootingG b H c η (m t)
  let f:=fun t=>A t/X (x t)
  let D:=fun t=>A t*shootingG b H c η (m t)
  have hX (t : ℝ) (ht : 0≤t) : 0<X (x t) := mul_pos (hstate t ht).1.1 (sub_pos.mpr (hstate t ht).1.2)
  have hH0 : 0<shootingH b l := div_pos (lt_trans ha.1 ha.2) (sub_pos.mpr (lt_trans hl.1 hl.2))
  have hEc : ContinuousOn E (Ici 0) := fun z hz=>(hEd z hz).continuousAt.continuousWithinAt
  have hHc : ContinuousOn (fun t=>shootingH b (m t)) (Ici 0) := by
    intro t ht
    exact ((shootingH_derivative b (m t) (lt_of_le_of_lt (hstate t ht).2.2 hl.2).ne).continuousAt.comp hcm.continuousAt).continuousWithinAt
  have hGc : ContinuousOn (fun t=>shootingG b H c η (m t)) (Ici 0) := by
    intro t ht
    have hh := (hstate t ht).2
    exact ((shootingG_height_differentiable b H c η (m t) hb
      ⟨lt_of_lt_of_le ha.1 hh.1,lt_of_le_of_lt hh.2 hl.2⟩ hη).continuousAt.comp hcm.continuousAt).continuousWithinAt
  have hXc : Continuous (fun t=>X (x t)) := by unfold X; fun_prop
  have hAc : ContinuousOn A (Ici 0) := hEc.mul (hHc.sub (continuousOn_const.mul hXc.continuousOn))
  have hvc : ContinuousOn v (Ici 0) := hXc.continuousOn.mul hGc
  have hfc : ContinuousOn f (Ici 0) := hAc.div hXc.continuousOn (fun t ht=>(hX t ht).ne')
  have hDc : ContinuousOn D (Ici 0) := hAc.mul hGc
  have hpair : ∀ u∈Ioo 0 T,∀ w∈Ioo T R,x u=x w → f u<f w := by
    intro u hu w hww he
    have hh:=shooting_time_pair_sign x m E a b l n k R T u w hb ha hl hk hK hs ⟨hT,hTR⟩ hu hww hTl he
      hstate hEpos hcm hEd hmd hmmono hanti hmono
    unfold f A lam
    rw [←he] at hh ⊢
    exact (div_lt_div_iff_of_pos_right (hX u hu.1.le)).mpr hh
  have hpairI := shooting_paired_integral_positive x v f 0 T R hT hTR hRx hcx.continuousOn
    (hvc.mono (fun _ hz=>hz.1)) (hfc.mono (fun _ hz=>hz.1)) (fun t ht=>hxd t ht.1)
    hanti (hmono.mono (fun _ hz=>hz.1)) hpair
  have hI : (∫ t in 0..R,f t*v t)=(∫ t in 0..R,D t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (lt_trans hT hTR).le] at ht
    change A t/X (x t)*(X (x t)*shootingG b H c η (m t))=A t*shootingG b H c η (m t)
    rw [←mul_assoc,div_mul_cancel₀ _ (hX t ht.1).ne']
  have hpos : 0<∫ t in 0..R,D t := hI ▸ hpairI
  have htail : ∀ t≥R,0≤D t := by
    intro t ht
    have ht0 : 0≤t := le_trans (lt_trans hT hTR).le ht
    have hm := (hstate t ht0).2
    have hml : l<m t := by rw [←hTl]; exact hmmono hT.le ht0 (lt_of_lt_of_le hTR ht)
    have hG := (shooting_g_sign b H c η (m t) l hb hη
      ⟨lt_of_lt_of_le ha.1 hm.1,lt_of_le_of_lt hm.2 hl.2⟩ ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩ hf).2.1.mpr hml
    have hHl := shooting_h_strictMono b hb.1 ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩
      ⟨lt_of_lt_of_le ha.1 hm.1,lt_of_le_of_lt hm.2 hl.2⟩ hml
    have hA : 0<A t := by
      rcases eq_or_lt_of_le ht with he|he
      · unfold A lam
        rw [←he,hRx,div_mul_cancel₀ _ (hX 0 le_rfl).ne']
        exact mul_pos (hEpos R (lt_trans hT hTR).le) (sub_pos.mpr (by rw [he]; exact hHl))
      · have hh : x 0<x t := by rw [←hRx]; exact hmono hTR.le (le_trans hTR.le ht) he
        exact shooting_unpaired_sign (x t) (x 0) (E t) (shootingH b (m t)) (shootingH b l) hs
          ⟨hh,(hstate t ht0).1.2⟩ (hEpos t ht0) hHl hH0
    exact (mul_pos hA hG).le
  have hDL : Tendsto (fun t=>∫ u in 0..t,D u) atTop (𝓝 Ik) := by
    have hh := hlim.sub (hcancel.const_mul lam)
    rw [mul_zero,sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hsub : uIcc 0 t⊆Ici 0 := by rw [uIcc_of_le ht]; exact fun _ hz=>hz.1
    have hi1 : IntervalIntegrable (fun u=>E u*shootingH b (m u)*shootingG b H c η (m u)) volume 0 t :=
      ((hEc.mul hHc).mul hGc).mono hsub |>.intervalIntegrable
    have hi2 : IntervalIntegrable (fun u=>E u*X (x u)*shootingG b H c η (m u)) volume 0 t :=
      ((hEc.mul hXc.continuousOn).mul hGc).mono hsub |>.intervalIntegrable
    change (∫ u in 0..t,E u*shootingH b (m u)*shootingG b H c η (m u))-lam*(∫ u in 0..t,E u*X (x u)*shootingG b H c η (m u)) =
      ∫ u in 0..t,D u
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub hi1 (hi2.const_mul lam)]
    apply intervalIntegral.integral_congr
    intro t _
    unfold D A
    ring
  have hle : (∫ u in 0..R,D u)≤Ik := by
    apply ge_of_tendsto hDL
    filter_upwards [eventually_ge_atTop R] with t ht
    have hR0 : 0≤R := (lt_trans hT hTR).le
    have hsub1 : uIcc 0 R⊆Ici 0 := by rw [uIcc_of_le hR0]; exact fun _ hz=>hz.1
    have hsub2 : uIcc R t⊆Ici 0 := by rw [uIcc_of_le ht]; exact fun _ hz=>le_trans hR0 hz.1
    have hi1 : IntervalIntegrable D volume 0 R := (hDc.mono hsub1).intervalIntegrable
    have hi2 : IntervalIntegrable D volume R t := (hDc.mono hsub2).intervalIntegrable
    have hn := intervalIntegral.integral_nonneg (μ:=volume) ht (fun u hu=>htail u hu.1)
    have hh := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.shooting_curvature_integral_strict_positive
