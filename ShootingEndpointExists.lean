module
public import ShootingLowerEndpoint

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_Dl_parameters (a b l : ℝ)
    (ha : 0<a ∧ a<l) (hl : l<b) (_hb : b<1) (hab : 2*b=1+a) :
    let k:=1-a/(2*l)
    1/2<k ∧ k<1/(2*b) ∧ shootingF b k l=1 ∧
      0<shootingF b k a ∧ shootingF b k a<1 := by
  dsimp only
  let k:=1-a/(2*l)
  have hl0 : 0<l := lt_trans ha.1 ha.2
  have hb0 : 0<b := lt_trans hl0 hl
  have hk1 : 1/2<k := by
    unfold k
    have h : a/(2*l)<1/2 := (div_lt_iff₀ (show 0<2*l by positivity)).mpr (by linarith [ha.2])
    linarith
  have hk0 : k<1/(2*b) := by
    have he : k=(2*l-a)/(2*l) := by unfold k; field_simp [hl0.ne']
    rw [he]
    apply (div_lt_div_iff₀ (show 0<2*l by positivity) (show 0<2*b by positivity)).mpr
    nlinarith [mul_pos (show 0<2*b-1 by linarith [ha.1]) (sub_pos.mpr hl)]
  have hFl : shootingF b k l=1 := by
    rw [shooting_nullcline b k l hb0.ne' hl.ne]
    unfold nullcline k
    field_simp [hl0.ne',sub_ne_zero.mpr hl.ne]
    linarith
  have hFa : 0<shootingF b k a := by
    unfold shootingF shootingH
    exact add_pos (div_pos (by norm_num) (mul_pos (by norm_num) hb0))
      (mul_pos (sub_pos.mpr hk0) (div_pos ha.1 (sub_pos.mpr (lt_trans ha.2 hl))))
  have hFa1 : shootingF b k a<1 := by
    rw [← hFl]
    exact shooting_F_strictMono b k hb0 hk0 ⟨ha.1,lt_trans ha.2 hl⟩ ⟨hl0,hl⟩ ha.2
  exact ⟨hk1,hk0,hFl,hFa,hFa1⟩

theorem shooting_lower_endpoint_existing_escape (a b l H c η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hab : 2*b=1+a)
    (hη : 0<η) (hf : activeF b H c l=0) :
    let k:=1-a/(2*l)
    ∃ (x m : ℝ→ℝ), Continuous x ∧ Continuous m ∧
      (∀ t≥0,0<x t ∧ x t<1) ∧ (m 0=a ∧ x 0=shootingF b k a) ∧
      (∃ t>0,m t=l ∧ 0<shootingW b k x m t ∧ ∀ z∈Ioo 0 t,m z∈Ioo a l) := by
  dsimp only
  let k:=1-a/(2*l)
  obtain ⟨_,hk,hFl,hFa,hFa1⟩ := shooting_Dl_parameters a b l ha hl hb.2 hab
  let n:=(l+b)/2
  have hn : l<n ∧ n<b := by unfold n; constructor <;> linarith
  obtain ⟨x,m,hcx,hcm,hxin,hstart,hxd,hmd,hdep⟩ :=
    shooting_global_extended_exists a b l n H c k η hb ha hn hη hf ⟨hFa,hFa1⟩
  have hsub : Icc a l ⊆ Icc a n := Icc_subset_Icc_right hn.1.le
  obtain ⟨u,hu,hinside⟩ := hdep
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ),m t<l :=
    hcm.continuousAt (Iio_mem_nhds (by rw [hstart.1]; exact ha.2))
  obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhds_iff.mp hnear
  let U:=min u (δ/2)
  have hU : 0<U := lt_min hu (by positivity)
  have hdep' : ∃ t>0,∀ z∈Ioc 0 t,m z∈Ioo a l := by
    refine ⟨U,hU,?_⟩
    intro z hz
    have h1 := (hinside z ⟨hz.1,le_trans hz.2 (min_le_left _ _)⟩).1
    have hzBall : z∈Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hz.1]
      have h := le_trans hz.2 (min_le_right u (δ/2))
      linarith
    exact ⟨h1,hδB hzBall⟩
  exact ⟨x,m,hcx,hcm,hxin,hstart,shooting_lower_endpoint_escape x m 0 a b l H c k η
    hb ha hl hη hk hf hFl hcm (fun t ht _=>hxin t ht) hstart
    (fun t ht hm=>hxd t ht (hsub hm)) (fun t ht hm=>hmd t ht (hsub hm)) hdep'⟩

end
end ViramelisIV
#print axioms ViramelisIV.shooting_Dl_parameters
#print axioms ViramelisIV.shooting_lower_endpoint_existing_escape
