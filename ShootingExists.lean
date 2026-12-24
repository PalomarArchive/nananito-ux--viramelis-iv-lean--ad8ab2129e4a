module
public import ClippedLogistic

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem shooting_global_extended_exists (a b l n H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b)
    (hη : 0<η) (hf : activeF b H c l=0)
    (hFa : 0<shootingF b k a ∧ shootingF b k a<1) :
    ∃ (x m : ℝ→ℝ), Continuous x ∧ Continuous m ∧
      (∀ t≥0,0<x t ∧ x t<1) ∧ (m 0=a ∧ x 0=shootingF b k a) ∧
      (∀ t≥0,m t∈Icc a n → HasDerivAt x (X (x t)*shootingG b H c η (m t)) t) ∧
      (∀ t≥0,m t∈Icc a n → HasDerivAt m (shootingW b k x m t) t) ∧
      (∃ u>0,∀ t∈Ioc 0 u,m t∈Ioo a n) := by
  let A:=a/2
  let N:=(n+b)/2
  have hA : 0<A := div_pos ha.1 (by norm_num)
  have hN : N<b := by unfold N; linarith [hl.2]
  have hAN : A≤N := by unfold A N; linarith [ha.1,ha.2,hl.1,hl.2]
  let F:=shootingVector b H c k η ∘ clampRect A N
  obtain ⟨K,L,hLip,hBound⟩ := clampRect_extension (shootingVector b H c k η) A N hAN
    (shootingVector_contDiffOn b H c k η A N hb hA hN hη)
  obtain ⟨z,hz0,hzd⟩ := bounded_lipschitz_ode_global F (shootingF b k a,a) K L hLip hBound
  let x:=fun t=>(z t).1
  let m:=fun t=>(z t).2
  have hcz : Continuous z := continuous_iff_continuousAt.mpr fun t=>(hzd t).continuousAt
  have hcx : Continuous x := continuous_fst.comp hcz
  have hcm : Continuous m := continuous_snd.comp hcz
  have hx0 : x 0=shootingF b k a := congrArg Prod.fst hz0
  have hm0 : m 0=a := congrArg Prod.snd hz0
  have hxdClip : ∀ t,HasDerivAt x (X (clampReal 0 1 (x t))*shootingG b H c η (clampReal A N (m t))) t := by
    intro t
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hzd t)
  have hmdClip : ∀ t,HasDerivAt m (shootingF b k (clampReal A N (m t))-clampReal 0 1 (x t)) t := by
    intro t
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hzd t)
  have hcv : Continuous (fun t=>shootingG b H c η (clampReal A N (m t))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let r:=clampReal A N (m t)
    have hr := clampReal_mem A N (m t) hAN
    have hr' : 0<r ∧ r<b := ⟨lt_of_lt_of_le hA hr.1,lt_of_le_of_lt hr.2 hN⟩
    have hnum : ContinuousAt (activeF b H c) r := by unfold activeF; fun_prop
    have hden : ContinuousAt (fun m:ℝ=>η*M m*(b-m)) r := by unfold M; fun_prop
    have hG : ContinuousAt (shootingG b H c η) r := hnum.div hden (by
      unfold M
      exact (mul_pos (mul_pos hη (mul_pos hr'.1 (sub_pos.mpr (lt_trans hr'.2 hb.2)))) (sub_pos.mpr hr'.2)).ne')
    have hcl : ContinuousAt (fun u=>clampReal A N (m u)) t := ((clampReal_lipschitz A N).continuous.comp hcm).continuousAt
    exact ContinuousAt.comp_of_eq (f:=fun u : ℝ=>clampReal A N (m u)) (x:=t) (y:=r) hG hcl rfl
  have hxin : ∀ t≥0,0<x t ∧ x t<1 :=
    clipped_logistic_interior x (fun t=>shootingG b H c η (clampReal A N (m t))) 0 (by rw [hx0]; exact hFa)
      hcx hcv (fun t ht=>hxdClip t)
  have hxdWide : ∀ t≥0,m t∈Icc A N → HasDerivAt x (X (x t)*shootingG b H c η (m t)) t := by
    intro t ht hm
    simpa only [clampReal_eq 0 1 (x t) ⟨(hxin t ht).1.le,(hxin t ht).2.le⟩,clampReal_eq A N (m t) hm] using hxdClip t
  have hmdWide : ∀ t≥0,m t∈Icc A N → HasDerivAt m (shootingW b k x m t) t := by
    intro t ht hm
    simpa only [shootingW,clampReal_eq 0 1 (x t) ⟨(hxin t ht).1.le,(hxin t ht).2.le⟩,clampReal_eq A N (m t) hm] using hmdClip t
  have haWide : a∈Ioo A N := by unfold A N; constructor <;> linarith [ha.1,ha.2,hl.1,hl.2]
  have hsub : Icc a n ⊆ Icc A N := Icc_subset_Icc haWide.1.le (by unfold N; linarith [hl.2])
  refine ⟨x,m,hcx,hcm,hxin,⟨hm0,hx0⟩,
    (fun t ht hm=>hxdWide t ht (hsub hm)),(fun t ht hm=>hmdWide t ht (hsub hm)),?_⟩
  have hm0W : m 0∈Icc A N := by rw [hm0]; exact Ioo_subset_Icc_self haWide
  have hwpos := shooting_initial_w_right_positive x m 0 a b l H c k η hb ha (lt_trans hl.1 hl.2) hη hf
    (hxin 0 le_rfl) ⟨hm0,hx0⟩ (hxdWide 0 le_rfl hm0W) (hmdWide 0 le_rfl hm0W)
  have hmNear : ∀ᶠ t in 𝓝[>] (0:ℝ),m t∈Ioo A N ∧ m t<n := by
    have h1 : ∀ᶠ t in 𝓝 (0:ℝ),m t∈Ioo A N := hcm.continuousAt
      (Ioo_mem_nhds (by rw [hm0]; exact haWide.1) (by rw [hm0]; exact haWide.2))
    have h2 : ∀ᶠ t in 𝓝 (0:ℝ),m t<n := hcm.continuousAt (Iio_mem_nhds (by rw [hm0]; exact lt_trans ha.2 hl.1))
    exact nhdsWithin_le_nhds (h1.and h2)
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhdsWithin_iff.mp (hwpos.and hmNear)
  let u:=ε/2
  have hu : 0<u := div_pos hε (by norm_num)
  have hlocal (t : ℝ) (ht : t∈Ioc 0 u) :
      0<shootingW b k x m t ∧ m t∈Ioo A N ∧ m t<n := by
    apply hεB
    refine ⟨?_,ht.1⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    unfold u at ht
    linarith [ht.2]
  refine ⟨u,hu,?_⟩
  intro t ht
  have hh := hlocal t ht
  have h := derivative_positive_endpoint m (shootingW b k x m) 0 t ht.1
    hcm.continuousOn
    (fun v hv=>hmdWide v hv.1.le (Ioo_subset_Icc_self (hlocal v ⟨hv.1,le_trans hv.2.le ht.2⟩).2.1))
    (fun v hv=>(hlocal v ⟨hv.1,le_trans hv.2.le ht.2⟩).1)
  exact ⟨by linarith [hm0],hh.2.2⟩

theorem shooting_outcomes_existing (a b l n H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b)
    (hη : 0<η) (hk : k<1/(2*b)) (hf : activeF b H c l=0)
    (hFa : 0<shootingF b k a ∧ shootingF b k a<1) (hFn : shootingF b k n=1) :
    ∃ (x m : ℝ→ℝ), Continuous x ∧ Continuous m ∧ (∀ t≥0,0<x t ∧ x t<1) ∧
      (m 0=a ∧ x 0=shootingF b k a) ∧
      (∀ t≥0,m t∈Icc a n → HasDerivAt x (X (x t)*shootingG b H c η (m t)) t) ∧
      (∀ t≥0,m t∈Icc a n → HasDerivAt m (shootingW b k x m t) t) ∧
      ((∃ t>0,m t=n ∧ 0<shootingW b k x m t ∧ ∀ z∈Ioo 0 t,m z∈Ioo a n) ∨
       (∃ t>0,m t=a ∧ shootingW b k x m t<0 ∧ shootingF b k a<x t ∧ ∀ z∈Ioo 0 t,m z∈Ioo a n) ∨
       (Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 n))) := by
  obtain ⟨x,m,hcx,hcm,hxin,hstart,hxd,hmd,hdep⟩ := shooting_global_extended_exists a b l n H c k η hb ha hl hη hf hFa
  exact ⟨x,m,hcx,hcm,hxin,hstart,hxd,hmd,shooting_three_outcomes_on_extended_path x m 0 a b l n H c k η
    hb ha hl hη hk hf hFn hcx hcm (fun t ht _=>hxin t ht) hstart hxd hmd hdep⟩

end
end ViramelisIV
#print axioms ViramelisIV.shooting_global_extended_exists
#print axioms ViramelisIV.shooting_outcomes_existing
