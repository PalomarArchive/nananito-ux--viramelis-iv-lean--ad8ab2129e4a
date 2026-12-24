module
public import ShootingSectionClassification
public import ShootingFamilyTrichotomy

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem clipped_section_outcome (Z : ℝ→ℝ→ℝ×ℝ) (G : ℝ→ℝ) (A N a b l H c η hi k S d : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A ∧ A<a) (ha : 0<a ∧ a<l) (hl : l<N ∧ N<b)
    (hab : 2*b=1+a) (hη : 0<η) (hf : activeF b H c l=0)
    (hhi : hi∈Ioo (shootingDl a l) (shootingK0 b)) (hnHi : shootingN a hi<N)
    (hk : k∈Ioo (shootingDl a l) hi)
    (hZ : ∀ j,Z j 0=(shootingF b j a,a) ∧
        ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t)
    (hS : 0<S) (hinside : ∀ t∈Ioc 0 S,(Z k t).2∈Ioo a (shootingN a k))
    (hms : l<(Z k S).2) (hu : 1-(Z k S).1<d)
    (hGlim : Tendsto G (𝓝[>] 0) (𝓝 (shootingN a k)))
    (hG : ∀ u∈Ioo 0 d,l<G u ∧ G u<shootingN a k ∧ HasDerivAt G
      (-(shootingF b k (G u)-(1-u))/(X (1-u)*shootingG b H c η (G u))) u) :
    (G (1-(Z k S).1)<(Z k S).2 → k∈robustEscape (fun j t=>(Z j t).2) (shootingN a) a) ∧
    ((Z k S).2<G (1-(Z k S).1) → k∈robustReturn (fun j t=>(Z j t).2) (shootingN a) a) := by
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
  change m 0=a ∧ x 0=shootingF b k a at hstart
  have hsub : Icc a n⊆Icc A N := Icc_subset_Icc hA.2.le hnN.le
  have hFl : shootingF b k l<1 := by rw [←hFn]; exact shooting_F_strictMono b k hb.1 hk'.2 ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩ ⟨by linarith [ha.1,ha.2,hln],hnB⟩ hln
  have htri := shooting_family_trichotomy Z A N a b l H c η hi k hb hA ha hl hab hη hf hhi hnHi hk hZ
  have hactual :
      (∃ t>S,m t=n ∧ ∀ z∈Icc 0 t,m z∈Icc a n) ∨
      (∃ t>S,m t=a ∧ ∀ z∈Icc 0 t,m z∈Icc a n) ∨
      (Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 n) ∧ ∀ z≥0,m z∈Icc a n) := by
    rcases htri with h|h|h
    · obtain ⟨T,hT,hE,hstay⟩ := h
      have hST : S<T := by
        by_contra hn
        push Not at hn
        exact (not_lt_of_ge hE.le) (hinside T ⟨hT,hn⟩).2
      obtain ⟨t,ht,htm,hbefore⟩ := shooting_first_boundary_contact m 0 S a n hcm hS hinside ⟨T,hST.le,Or.inr hE.le⟩
      have htT : t≤T := by by_contra hn; push Not at hn; exact (not_lt_of_ge hE.le) (hbefore T ⟨hT,hn⟩).2
      have htn : m t=n := htm.resolve_left (ne_of_gt (hstay t ⟨lt_trans hS ht,htT⟩))
      left
      refine ⟨t,ht,htn,?_⟩
      intro z hz
      rcases eq_or_lt_of_le hz.1 with h|h
      · rw [←h,hstart.1]; exact ⟨le_rfl,(lt_trans ha.2 hln).le⟩
      · rcases eq_or_lt_of_le hz.2 with he|he
        · rw [he,htn]; exact ⟨(lt_trans ha.2 hln).le,le_rfl⟩
        · exact Ioo_subset_Icc_self (hbefore z ⟨h,he⟩)
    · obtain ⟨T,hT,hR,hstay⟩ := h
      have hST : S<T := by
        by_contra hn
        push Not at hn
        exact (not_lt_of_ge hR.le) (hinside T ⟨hT,hn⟩).1
      obtain ⟨t,ht,htm,hbefore⟩ := shooting_first_boundary_contact m 0 S a n hcm hS hinside ⟨T,hST.le,Or.inl hR.le⟩
      have htT : t≤T := by by_contra hn; push Not at hn; exact (not_lt_of_ge hR.le) (hbefore T ⟨hT,hn⟩).1
      have hta : m t=a := htm.resolve_right (ne_of_lt (hstay t ⟨(lt_trans hS ht).le,htT⟩))
      right; left
      refine ⟨t,ht,hta,?_⟩
      intro z hz
      rcases eq_or_lt_of_le hz.1 with h|h
      · rw [←h,hstart.1]; exact ⟨le_rfl,(lt_trans ha.2 hln).le⟩
      · rcases eq_or_lt_of_le hz.2 with he|he
        · rw [he,hta]; exact ⟨le_rfl,(lt_trans ha.2 hln).le⟩
        · exact Ioo_subset_Icc_self (hbefore z ⟨h,he⟩)
    · right; right
      refine ⟨h.1.1,h.1.2,?_⟩
      intro z hz
      rcases eq_or_lt_of_le hz with he|he
      · rw [←he,hstart.1]; exact ⟨le_rfl,(lt_trans ha.2 hln).le⟩
      · exact Ioo_subset_Icc_self (h.2 z he)
  have hc := shooting_section_side_classification x m G S a b l n H c k η d hb ha ⟨hln,hnB⟩ hη hk'.2 hf hFn hFa.1 hFl hS hstart hcm
    (fun t ht _=>hxin t ht) (fun t ht hm=>hxd t ht (hsub hm)) (fun t ht hm=>hmd t ht (hsub hm))
    ⟨hms,(hinside S ⟨hS,le_rfl⟩).2⟩ hu hGlim hG hactual
  constructor
  · intro hs
    obtain ⟨t,ht,htn,hclosed⟩ := hc.1 hs
    rcases htri with h|h|h
    · exact h
    · obtain ⟨T,hT,hR,hstay⟩ := h
      rcases le_total t T with he|he
      · exact False.elim ((ne_of_lt (hstay t ⟨(lt_trans hS ht).le,he⟩)) htn)
      · exact False.elim ((not_lt_of_ge (hclosed T ⟨hT.le,he⟩).1) hR)
    · exact False.elim ((ne_of_lt (h.2 t (lt_trans hS ht)).2) htn)
  · intro hs
    obtain ⟨t,ht,hta,hclosed⟩ := hc.2 hs
    rcases htri with h|h|h
    · obtain ⟨T,hT,hE,hstay⟩ := h
      rcases le_total t T with he|he
      · exact False.elim ((ne_of_gt (hstay t ⟨lt_trans hS ht,he⟩)) hta)
      · exact False.elim ((not_lt_of_ge (hclosed T ⟨hT.le,he⟩).2) hE)
    · exact h
    · exact False.elim ((ne_of_gt (h.2 t (lt_trans hS ht)).1) hta)

end
end ViramelisIV
#print axioms ViramelisIV.clipped_section_outcome
