module
public import ShootingGlobalPartition

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem robust_return_rescaled_segment (Z : ℝ→ℝ→ℝ×ℝ) (A N a b l H c η hi k : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A ∧ A<a) (ha : 0<a ∧ a<l) (hl : l<N ∧ N<b)
    (hab : 2*b=1+a) (hη : 0<η) (hf : activeF b H c l=0)
    (hhi : hi∈Ioo (shootingDl a l) (shootingK0 b)) (hnHi : shootingN a hi<N)
    (hk : k∈Ioo (shootingDl a l) hi)
    (hZ : ∀ j,Z j 0=(shootingF b j a,a) ∧
        ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t)
    (hret : k∈robustReturn (fun j t=>(Z j t).2) (shootingN a) a) :
    let x:=fun t=>(Z k t).1
    let m:=fun t=>(Z k t).2
    let n:=shootingN a k
    ∃ T>0,Continuous x ∧ Continuous m ∧
      (m 0=a ∧ x 0=shootingF b k a) ∧ m T=a ∧ shootingF b k a<x T ∧
      (∀ t∈Icc 0 T,(0<x t ∧ x t<1) ∧ m t∈Icc a n) ∧
      (∀ t∈Ioo 0 T,m t∈Ioo a n) ∧
      (∀ t∈Icc 0 T,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t) ∧
      (∀ t∈Icc 0 T,HasDerivAt m (shootingW b k x m t) t) := by
  dsimp only
  let x:=fun t=>(Z k t).1
  let m:=fun t=>(Z k t).2
  let n:=shootingN a k
  have hk' : k∈Ioo (shootingDl a l) (shootingK0 b) := ⟨hk.1,lt_trans hk.2 hhi.2⟩
  have geom := shooting_parameter_geometry a b l k ha (lt_trans hl.1 hl.2) hb.2 hab hk'
  have geomHi := shooting_parameter_geometry a b l hi ha (lt_trans hl.1 hl.2) hb.2 hab hhi
  have hFa : 0<shootingF b k a ∧ shootingF b k a<1 := ⟨lt_trans (by linarith [geom.1]) geom.2.2.2.2.2.2.2.2.1,geom.2.2.2.2.2.2.2.2.2⟩
  have hln : l<n := geom.2.2.2.2.2.1
  have hnB : n<b := geom.2.2.2.2.2.2.1
  have hnN : n<N := lt_trans (shootingN_strictMono a ha.1 (show k∈Iio 1 from geom.2.2.2.1) (show hi∈Iio 1 from geomHi.2.2.2.1) hk.2) hnHi
  have hAN : A≤N := by linarith [hA.2,ha.2,hl.1]
  obtain ⟨hcx,hcm,hxin,hstart,hxd,hmd⟩ := clipped_shooting_family_coordinates Z A N a b H c k η hb hA.1 hAN hl.2 hη hFa hZ
  change m 0=a ∧ x 0=shootingF b k a at hstart
  obtain ⟨u,hu,hdep⟩ := clipped_shooting_departure_inside Z A N a b l n H c η k hb hA ha ⟨lt_trans ha.2 hln,hnN⟩ hl.2
    (lt_trans hl.1 hl.2) hη hf hFa hZ
  obtain ⟨T,hT,hR,hstay⟩ := hret
  have huT : u<T := by
    by_contra hn
    push Not at hn
    exact (not_lt_of_ge hR.le) (hdep T ⟨hT,hn⟩).1
  obtain ⟨t,ht,htm,hbefore⟩ := shooting_first_boundary_contact m 0 u a n hcm hu hdep ⟨T,huT.le,Or.inl hR.le⟩
  have ht0 : 0<t := lt_trans hu ht
  have htT : t≤T := by by_contra hn; push Not at hn; exact (not_lt_of_ge hR.le) (hbefore T ⟨hT,hn⟩).1
  have hta : m t=a := htm.resolve_right (ne_of_lt (hstay t ⟨ht0.le,htT⟩))
  have hclosed : ∀ z∈Icc 0 t,m z∈Icc a n := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with h|h
    · rw [←h,hstart.1]; exact ⟨le_rfl,(lt_trans ha.2 hln).le⟩
    · rcases eq_or_lt_of_le hz.2 with he|he
      · rw [he,hta]; exact ⟨le_rfl,(lt_trans ha.2 hln).le⟩
      · exact Ioo_subset_Icc_self (hbefore z ⟨h,he⟩)
  have hsub : Icc a n⊆Icc A N := Icc_subset_Icc hA.2.le hnN.le
  have hh := shooting_local_return_strict x m 0 t a b l H c k η hb hη hk'.2 ha (lt_trans hl.1 hl.2) hf
    (fun z hz=>⟨hxin z hz.1,lt_of_lt_of_le ha.1 (hclosed z hz).1,lt_of_le_of_lt (hclosed z hz).2 hnB⟩)
    (fun z hz=>hxd z hz.1 (hsub (hclosed z hz))) (fun z hz=>hmd z hz.1 (hsub (hclosed z hz)))
    hstart ht0 hta (fun z hz=>(hbefore z hz).1)
  exact ⟨t,ht0,hcx,hcm,hstart,hta,hh.2,fun z hz=>⟨hxin z hz.1,hclosed z hz⟩,hbefore,
    fun z hz=>hxd z hz.1 (hsub (hclosed z hz)),fun z hz=>hmd z hz.1 (hsub (hclosed z hz))⟩

end
end ViramelisIV
#print axioms ViramelisIV.robust_return_rescaled_segment
