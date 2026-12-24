module
public import ShootingClosedOpen

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def shootingConnection (Z : ℝ→ℝ→ℝ×ℝ) (a k : ℝ) : Prop :=
  Tendsto (fun t=>(Z k t).1) atTop (𝓝 1) ∧ Tendsto (fun t=>(Z k t).2) atTop (𝓝 (shootingN a k))

theorem shooting_family_trichotomy (Z : ℝ→ℝ→ℝ×ℝ) (A N a b l H c η hi k : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A ∧ A<a) (ha : 0<a ∧ a<l) (hl : l<N ∧ N<b)
    (hab : 2*b=1+a) (hη : 0<η) (hf : activeF b H c l=0)
    (hhi : hi∈Ioo (shootingDl a l) (shootingK0 b)) (hnHi : shootingN a hi<N)
    (hk : k∈Ioo (shootingDl a l) hi)
    (hZ : ∀ j,Z j 0=(shootingF b j a,a) ∧
      ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t) :
    k∈robustEscape (fun j t=>(Z j t).2) (shootingN a) a ∨
    k∈robustReturn (fun j t=>(Z j t).2) (shootingN a) a ∨
    (shootingConnection Z a k ∧ ∀ t>0,(Z k t).2∈Ioo a (shootingN a k)) := by
  let x:=fun t=>(Z k t).1
  let m:=fun t=>(Z k t).2
  let n:=shootingN a k
  have hk' : k∈Ioo (shootingDl a l) (shootingK0 b) := ⟨hk.1,lt_trans hk.2 hhi.2⟩
  have geom := shooting_parameter_geometry a b l k ha (lt_trans hl.1 hl.2) hb.2 hab hk'
  have geomHi := shooting_parameter_geometry a b l hi ha (lt_trans hl.1 hl.2) hb.2 hab hhi
  have hFa : 0<shootingF b k a ∧ shootingF b k a<1 := ⟨lt_trans (by linarith [geom.1]) geom.2.2.2.2.2.2.2.2.1,geom.2.2.2.2.2.2.2.2.2⟩
  have hln : l<n := geom.2.2.2.2.2.1
  have hnB : n<b := geom.2.2.2.2.2.2.1
  have hFn : shootingF b k n=1 := geom.2.2.2.2.2.2.2.1
  have hnN : n<N := lt_trans (shootingN_strictMono a ha.1 (show k∈Iio 1 from geom.2.2.2.1) (show hi∈Iio 1 from geomHi.2.2.2.1) hk.2) hnHi
  have hAN : A≤N := by linarith [hA.2,ha.2,hl.1]
  obtain ⟨hcx,hcm,hxin,hstart,hxd,hmd⟩ := clipped_shooting_family_coordinates Z A N a b H c k η hb hA.1 hAN hl.2 hη hFa hZ
  obtain ⟨u,hu,hdep⟩ := clipped_shooting_departure_inside Z A N a b l n H c η k hb hA ha ⟨lt_trans ha.2 hln,hnN⟩ hl.2
    (lt_trans hl.1 hl.2) hη hf hFa hZ
  have hsub : Icc a n⊆Icc A N := Icc_subset_Icc hA.2.le hnN.le
  change m 0=a ∧ x 0=shootingF b k a at hstart
  by_cases hex : ∃ t≥u,m t≤a ∨ n≤m t
  · obtain ⟨t,ht,htm,hbefore⟩ := shooting_first_boundary_contact m 0 u a n hcm hu hdep hex
    have ht0 : 0<t := lt_trans hu ht
    have hclosed : ∀ z∈Icc 0 t,m z∈Icc a n := by
      intro z hz
      rcases eq_or_lt_of_le hz.1 with h|h
      · rw [←h,hstart.1]; exact ⟨le_rfl,(lt_trans ha.2 hln).le⟩
      · rcases eq_or_lt_of_le hz.2 with he|he
        · rw [he]; rcases htm with h'|h'
          · rw [h']; exact ⟨le_rfl,(lt_trans ha.2 hln).le⟩
          · rw [h']; exact ⟨(lt_trans ha.2 hln).le,le_rfl⟩
        · exact Ioo_subset_Icc_self (hbefore z ⟨h,he⟩)
    have hmdt := hmd t ht0.le (hsub (hclosed t ⟨ht0.le,le_rfl⟩))
    rcases htm with hma|hmn
    · right; left
      have hh := shooting_local_return_strict x m 0 t a b l H c k η hb hη hk'.2 ha (lt_trans hl.1 hl.2) hf
        (fun z hz=>⟨hxin z hz.1,lt_of_lt_of_le ha.1 (hclosed z hz).1,lt_of_le_of_lt (hclosed z hz).2 hnB⟩)
        (fun z hz=>hxd z hz.1 (hsub (hclosed z hz))) (fun z hz=>hmd z hz.1 (hsub (hclosed z hz)))
        hstart ht0 hma (fun z hz=>(hbefore z hz).1)
      have hbefore' : ∀ z∈Ico 0 t,m z<n := by
        intro z hz
        rcases eq_or_lt_of_le hz.1 with h|h
        · rw [←h,hstart.1]; exact lt_trans ha.2 hln
        · exact (hbefore z ⟨h,hz.2⟩).2
      obtain ⟨T,hT,hR,hStay⟩ := transverse_lower_contact_robust m 0 t a n (shootingW b k x m t) ht0 (lt_trans ha.2 hln)
        hma hbefore' hcm hh.1 hmdt
      exact ⟨T,hT,hR,hStay⟩
    · left
      have htw : 0<shootingW b k x m t := by unfold shootingW; rw [hmn,hFn]; exact sub_pos.mpr (hxin t ht0.le).2
      obtain ⟨T,hT,hE,hStay⟩ := transverse_upper_contact_robust m 0 t a n (shootingW b k x m t) ht0 (lt_trans ha.2 hln)
        hmn (fun z hz=>(hbefore z hz).1) hcm htw hmdt
      exact ⟨T,hT,hE,hStay⟩
  · right; right
    push Not at hex
    have hpos : ∀ t>0,m t∈Ioo a n := by
      intro t ht
      by_cases h : t≤u
      · exact hdep t ⟨ht,h⟩
      · exact hex t (le_of_not_ge h)
    have hclosed : ∀ t≥0,m t∈Icc a n := by
      intro t ht
      rcases eq_or_lt_of_le ht with h|h
      · rw [←h,hstart.1]; exact ⟨le_rfl,(lt_trans ha.2 hln).le⟩
      · exact Ioo_subset_Icc_self (hpos t h)
    exact ⟨shooting_confined_connection x m 0 a b l n H c k η hb ha ⟨hln,hnB⟩ hη hk'.2 hf hFn
      (fun t ht=>⟨hxin t ht,hclosed t ht⟩) hstart
      (fun t ht=>hxd t ht (hsub (hclosed t ht))) (fun t ht=>hmd t ht (hsub (hclosed t ht))),hpos⟩

end
end ViramelisIV
#print axioms ViramelisIV.shooting_family_trichotomy
