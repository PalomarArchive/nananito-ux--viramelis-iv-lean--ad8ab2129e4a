module
public import ShootingFamilyTrichotomy

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem open_disjoint_closed_interval_gap (E R : Set ℝ) (lo hi : ℝ)
    (hlt : lo<hi) (he : IsOpen E) (hr : IsOpen R) (hd : Disjoint E R)
    (hlo : lo∈E) (hhi : hi∈R) :
    ∃ k∈Ioo lo hi,k∉E ∧ k∉R := by
  by_contra hn
  push Not at hn
  have hsub : Icc lo hi⊆E∪R := by
    intro k hk
    rcases eq_or_lt_of_le hk.1 with h|h
    · rw [←h]; exact Or.inl hlo
    · rcases eq_or_lt_of_le hk.2 with hh|hh
      · rw [hh]; exact Or.inr hhi
      · by_cases he' : k∈E
        · exact Or.inl he'
        · exact Or.inr (hn k ⟨h,hh⟩ he')
  rcases isPreconnected_Icc.subset_or_subset he hr hd hsub with h|h
  · exact Set.disjoint_left.mp hd (h ⟨hlt.le,le_rfl⟩) hhi
  · exact Set.disjoint_left.mp hd hlo (h ⟨le_rfl,hlt.le⟩)

theorem shooting_connection_exists (a b l H c η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hab : 2*b=1+a)
    (hη : 0<η) (hf : activeF b H c l=0) :
    ∃ k∈Ioo (shootingDl a l) (shootingK0 b), ∃ x m : ℝ→ℝ,
      Continuous x ∧ Continuous m ∧
      (m 0=a ∧ x 0=shootingF b k a) ∧
      (∀ t≥0,0<x t ∧ x t<1) ∧
      (∀ t>0,m t∈Ioo a (shootingN a k)) ∧
      (∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (shootingW b k x m t) t) ∧
      (∀ t>0,0<shootingW b k x m t) ∧
      Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN a k)) := by
  obtain ⟨A,N,hi,Z,hA,hAa,hhi,hnHi,hNb,hZ,hR⟩ := shooting_returning_parameter_family a b l H c η hb ha hl hab hη hf
  have geomHi := shooting_parameter_geometry a b l hi ha hl hb.2 hab hhi
  have hlnHi : l<shootingN a hi := geomHi.2.2.2.2.2.1
  have hlN : l<N := lt_trans hlnHi hnHi
  have hE := clipped_shooting_lower_endpoint_robust Z A N a b l H c η hb ⟨hA,hAa⟩ ha ⟨hlN,hNb⟩ hab hη hf hZ
  let lo:=shootingDl a l
  let p:=clampReal lo hi
  let M:=fun k t=>(Z (p k) t).2
  let n:=fun k=>shootingN a (p k)
  let E:=robustEscape M n a
  let R:=robustReturn M n a
  obtain ⟨he,hr⟩ := shooting_closed_parameter_family_open Z A N a b l H c η hi hb ⟨hA,hAa⟩ ha ⟨hlN,hNb⟩ hab hη hf hhi hZ
  have hp (k : ℝ) (hk : k∈Icc lo hi) : p k=k := clampReal_eq lo hi k hk
  have hloE : lo∈E := by
    obtain ⟨T,hT,hesc,hstay⟩ := hE
    refine ⟨T,hT,?_,?_⟩
    · change shootingN a (p lo)<(Z (p lo) T).2
      rw [hp lo ⟨le_rfl,hhi.1.le⟩]
      exact hesc
    · intro t ht
      change a<(Z (p lo) t).2
      rw [hp lo ⟨le_rfl,hhi.1.le⟩]
      exact hstay t ht
  have hhiR : hi∈R := by
    obtain ⟨T,hT,hret,hstay⟩ := hR
    refine ⟨T,hT,?_,?_⟩
    · change (Z (p hi) T).2<a
      rw [hp hi ⟨hhi.1.le,le_rfl⟩]
      exact hret
    · intro t ht
      change (Z (p hi) t).2<shootingN a (p hi)
      rw [hp hi ⟨hhi.1.le,le_rfl⟩]
      exact hstay t ht
  obtain ⟨k,hk,hne,hnr⟩ := open_disjoint_closed_interval_gap E R lo hi hhi.1 he hr
    (robust_return_escape_disjoint M n a).symm hloE hhiR
  have hpk := hp k (Ioo_subset_Icc_self hk)
  have hk' : k∈Ioo (shootingDl a l) (shootingK0 b) := ⟨hk.1,lt_trans hk.2 hhi.2⟩
  have hcon : shootingConnection Z a k ∧ ∀ t>0,(Z k t).2∈Ioo a (shootingN a k) := by
    rcases shooting_family_trichotomy Z A N a b l H c η hi k hb ⟨hA,hAa⟩ ha ⟨hlN,hNb⟩ hab hη hf hhi hnHi hk hZ with h|h|h
    · exfalso; apply hne
      obtain ⟨T,hT,hesc,hStay⟩ := h
      refine ⟨T,hT,?_,?_⟩
      · change shootingN a (p k)<(Z (p k) T).2
        rw [hpk]; exact hesc
      · intro t ht
        change a<(Z (p k) t).2
        rw [hpk]; exact hStay t ht
    · exfalso; apply hnr
      obtain ⟨T,hT,hret,hStay⟩ := h
      refine ⟨T,hT,?_,?_⟩
      · change (Z (p k) T).2<a
        rw [hpk]; exact hret
      · intro t ht
        change (Z (p k) t).2<shootingN a (p k)
        rw [hpk]; exact hStay t ht
    · exact h
  let x:=fun t=>(Z k t).1
  let m:=fun t=>(Z k t).2
  have geom := shooting_parameter_geometry a b l k ha hl hb.2 hab hk'
  have hFa : 0<shootingF b k a ∧ shootingF b k a<1 := ⟨lt_trans (by linarith [geom.1]) geom.2.2.2.2.2.2.2.2.1,geom.2.2.2.2.2.2.2.2.2⟩
  have hln : l<shootingN a k := geom.2.2.2.2.2.1
  have hnb : shootingN a k<b := geom.2.2.2.2.2.2.1
  have hFn : shootingF b k (shootingN a k)=1 := geom.2.2.2.2.2.2.2.1
  have hnN : shootingN a k<N := lt_trans (shootingN_strictMono a ha.1 (show k∈Iio 1 from geom.2.2.2.1) (show hi∈Iio 1 from geomHi.2.2.2.1) hk.2) hnHi
  obtain ⟨hcx,hcm,hxin,hstart,hxd,hmd⟩ := clipped_shooting_family_coordinates Z A N a b H c k η hb hA (by linarith [hAa,ha.2,hlN]) hNb hη hFa hZ
  change m 0=a ∧ x 0=shootingF b k a at hstart
  have hstate : ∀ t≥0,a≤m t ∧ m t<shootingN a k := by
    intro t ht
    rcases eq_or_lt_of_le ht with h|h
    · rw [←h,hstart.1]; exact ⟨le_rfl,lt_trans ha.2 hln⟩
    · exact ⟨(hcon.2 t h).1.le,(hcon.2 t h).2⟩
  have hs : ∀ t≥0,m t∈Icc A N := fun t ht=>⟨le_trans hAa.le (hstate t ht).1,le_trans (hstate t ht).2.le hnN.le⟩
  have hxd' : ∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t := fun t ht=>hxd t ht (hs t ht)
  have hmd' : ∀ t≥0,HasDerivAt m (shootingW b k x m t) t := fun t ht=>hmd t ht (hs t ht)
  have hw := shooting_connection_w_positive x m 0 a b l (shootingN a k) H c k η hb ha ⟨hln,hnb⟩ hη hk'.2 hf hFn
    (fun t ht=>⟨hxin t ht,hstate t ht⟩) (fun t ht=>(hcon.2 t ht).1) hstart hxd' hmd' hcon.1.2
  exact ⟨k,hk',x,m,hcx,hcm,hstart,hxin,hcon.2,hxd',hmd',hw,hcon.1.1,hcon.1.2⟩

end
end ViramelisIV
#print axioms ViramelisIV.open_disjoint_closed_interval_gap
#print axioms ViramelisIV.shooting_connection_exists
