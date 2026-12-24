module
public import ShootingResize
public import ShootingUniformDeparture

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem clipped_shooting_departure_inside (Z : ℝ→ℝ→ℝ×ℝ) (A N a b l n H c η k : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A ∧ A<a) (ha : 0<a ∧ a<l) (han : a<n ∧ n<N)
    (hNb : N<b) (hl : l<b) (hη : 0<η) (hf : activeF b H c l=0)
    (hFa : 0<shootingF b k a ∧ shootingF b k a<1)
    (hZ : ∀ j,Z j 0=(shootingF b j a,a) ∧
      ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t) :
    ∃ u>0,∀ t∈Ioc 0 u,(Z k t).2∈Ioo a n := by
  obtain ⟨d,hd,ε,hε,hdep⟩ := clipped_shooting_uniform_departure Z A N a b l H c η k 1 hb hA.1 hA.2 ha
    (lt_trans han.1 han.2) hNb hl hη zero_lt_one hf hFa hZ
  let m:=fun t=>(Z k t).2
  have hc : Continuous m := continuous_snd.comp (continuous_iff_continuousAt.mpr fun t=>((hZ k).2 t).continuousAt)
  have hm0 : m 0=a := congrArg Prod.snd (hZ k).1
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ),m t<n := hc.continuousAt (Iio_mem_nhds (by rw [hm0]; exact han.1))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let u:=min d (r/2)
  have hu : 0<u := lt_min hd.1 (div_pos hr (by norm_num))
  refine ⟨u,hu,?_⟩
  intro t ht
  have hu1 : t≤d := le_trans ht.2 (min_le_left _ _)
  have hu2 : t<r := by have hh:=le_trans ht.2 (min_le_right d (r/2)); linarith
  exact ⟨hdep k (by simpa only [sub_self,abs_zero] using hε) t ⟨ht.1,hu1⟩,
    hball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]; exact hu2)⟩

theorem clipped_shooting_lower_endpoint_robust (Z : ℝ→ℝ→ℝ×ℝ) (A N a b l H c η : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A ∧ A<a) (ha : 0<a ∧ a<l)
    (hl : l<N ∧ N<b) (hab : 2*b=1+a) (hη : 0<η) (hf : activeF b H c l=0)
    (hZ : ∀ j,Z j 0=(shootingF b j a,a) ∧
      ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t) :
    shootingDl a l∈robustEscape (fun k t=>(Z k t).2) (shootingN a) a := by
  let k:=shootingDl a l
  let x:=fun t=>(Z k t).1
  let m:=fun t=>(Z k t).2
  obtain ⟨hk1,hk2,hFl,hFa,hFa1⟩ := shooting_Dl_parameters a b l ha (lt_trans hl.1 hl.2) hb.2 hab
  have hAN : A≤N := by linarith [hA.2,ha.2,hl.1]
  obtain ⟨_,hcm,hxin,hstart,hxd,hmd⟩ := clipped_shooting_family_coordinates Z A N a b H c k η hb hA.1 hAN hl.2 hη ⟨hFa,hFa1⟩ hZ
  obtain ⟨u,hu,hdep⟩ := clipped_shooting_departure_inside Z A N a b l l H c η k hb hA ha ⟨ha.2,hl.1⟩ hl.2
    (lt_trans hl.1 hl.2) hη hf ⟨hFa,hFa1⟩ hZ
  have hs : Icc a l⊆Icc A N := Icc_subset_Icc hA.2.le hl.1.le
  obtain ⟨t,ht,htm,htw,hbefore⟩ := shooting_lower_endpoint_escape x m 0 a b l H c k η hb ha (lt_trans hl.1 hl.2) hη hk2 hf hFl hcm
    (fun z hz _=>hxin z hz) hstart (fun z hz hh=>hxd z hz (hs hh)) (fun z hz hh=>hmd z hz (hs hh)) ⟨u,hu,hdep⟩
  have hmt : m t∈Icc A N := by rw [htm]; exact ⟨by linarith [hA.2,ha.2],hl.1.le⟩
  obtain ⟨T,hT,hEscape,hstay⟩ := transverse_upper_contact_robust m 0 t a l (shootingW b k x m t) ht ha.2 htm
    (fun z hz=>(hbefore z hz).1) hcm htw (hmd t ht.le hmt)
  have hn : shootingN a k=l := by
    unfold k shootingDl shootingN
    have hh : l≠0 := (lt_trans ha.1 ha.2).ne'
    field_simp [hh,ha.1.ne']; ring
  change ∃ T>0,shootingN a k<m T ∧ ∀ z∈Ioc 0 T,a<m z
  exact ⟨T,hT,by rw [hn]; exact hEscape,hstay⟩

end
end ViramelisIV
#print axioms ViramelisIV.clipped_shooting_departure_inside
#print axioms ViramelisIV.clipped_shooting_lower_endpoint_robust
