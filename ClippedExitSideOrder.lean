module
public import ClippedStripComparison

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem clipped_opposite_contacts_impossible
    (Z W : ℝ→ℝ×ℝ) (A N A' N' a n b H c k η E R : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<A ∧ A≤a) (ha' : 0<A' ∧ A'≤a)
    (hn : a<n ∧ n≤N ∧ N<b) (hn' : n≤N' ∧ N'<b) (hη : 0<η)
    (h0 : Z 0=W 0)
    (hZ : ∀ t,HasDerivAt Z (clippedShootingField A N b H c k η (Z t)) t)
    (hW : ∀ t,HasDerivAt W (clippedShootingField A' N' b H c k η (W t)) t)
    (hE : 0<E) (hR : 0<R)
    (he : (Z E).2=n) (hr : (W R).2=a)
    (heI : ∀ t∈Ioo 0 E,(Z t).2∈Ioo a n)
    (hrI : ∀ t∈Ioo 0 R,(W t).2∈Ioo a n)
    (heC : ∀ t∈Icc 0 E,(Z t).1∈Icc (0:ℝ) 1 ∧ (Z t).2∈Icc a n)
    (hrC : ∀ t∈Icc 0 R,(W t).1∈Icc (0:ℝ) 1 ∧ (W t).2∈Icc a n) : False := by
  let T:=min E R
  have hT : 0<T := lt_min hE hR
  have hmatch := clipped_solutions_agree_in_strip Z W A N A' N' a n b H c k η T hb ha ha'
    ⟨hn.1.le,hn.2⟩ hn' hη h0 hZ hW
    (fun t ht=>heC t ⟨ht.1,le_trans ht.2 (min_le_left _ _)⟩)
    (fun t ht=>hrC t ⟨ht.1,le_trans ht.2 (min_le_right _ _)⟩)
  have hh := congrArg Prod.snd (hmatch T ⟨hT.le,le_rfl⟩)
  rcases lt_trichotomy E R with h|h|h
  · have hh' : (Z E).2=(W E).2 := by simpa [T,min_eq_left h.le] using hh
    linarith [(hrI E ⟨hE,h⟩).2]
  · have hh' : (Z E).2=(W R).2 := by simpa [T,h] using hh
    linarith [hn.1]
  · have hh' : (Z R).2=(W R).2 := by simpa [T,min_eq_right h.le] using hh
    linarith [(heI R ⟨hR,h⟩).1]

theorem clipped_contact_vs_confined_impossible
    (Z W : ℝ→ℝ×ℝ) (A N A' N' a n b H c k η T : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<A ∧ A≤a) (ha' : 0<A' ∧ A'≤a)
    (hn : a<n ∧ n≤N ∧ N<b) (hn' : n≤N' ∧ N'<b) (hη : 0<η)
    (h0 : Z 0=W 0)
    (hZ : ∀ t,HasDerivAt Z (clippedShootingField A N b H c k η (Z t)) t)
    (hW : ∀ t,HasDerivAt W (clippedShootingField A' N' b H c k η (W t)) t)
    (hT : 0<T) (he : (Z T).2=n ∨ (Z T).2=a)
    (heC : ∀ t∈Icc 0 T,(Z t).1∈Icc (0:ℝ) 1 ∧ (Z t).2∈Icc a n)
    (hrC : ∀ t∈Icc 0 T,(W t).1∈Icc (0:ℝ) 1 ∧ (W t).2∈Icc a n)
    (hrI : (W T).2∈Ioo a n) : False := by
  have hmatch := clipped_solutions_agree_in_strip Z W A N A' N' a n b H c k η T hb ha ha'
    ⟨hn.1.le,hn.2⟩ hn' hη h0 hZ hW heC hrC
  have hh := congrArg Prod.snd (hmatch T ⟨hT.le,le_rfl⟩)
  rcases he with he|he <;> linarith [hrI.1,hrI.2]

theorem clipped_family_exit_side_order (Z : ℝ→ℝ→ℝ×ℝ) (A N a b l H c η hi kstar k : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A ∧ A<a) (ha : 0<a ∧ a<l) (hl : l<N ∧ N<b)
    (hab : 2*b=1+a) (hη : 0<η) (hf : activeF b H c l=0)
    (hhi : hi∈Ioo (shootingDl a l) (shootingK0 b)) (hnHi : shootingN a hi<N)
    (hk : k∈Ioo (shootingDl a l) hi)
    (hstar : criticalConnectionAt a b l H c η kstar)
    (hZ : ∀ j,Z j 0=(shootingF b j a,a) ∧
        ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t) :
    (k∈robustEscape (fun q t=>(Z q t).2) (shootingN a) a → k<kstar) ∧
    (k∈robustReturn (fun q t=>(Z q t).2) (shootingN a) a → kstar<k) := by
  let n:=shootingN a k
  have hk' : k∈Ioo (shootingDl a l) (shootingK0 b) := ⟨hk.1,lt_trans hk.2 hhi.2⟩
  have geom := shooting_parameter_geometry a b l k ha (lt_trans hl.1 hl.2) hb.2 hab hk'
  have geomHi := shooting_parameter_geometry a b l hi ha (lt_trans hl.1 hl.2) hb.2 hab hhi
  have han : a<n := lt_trans ha.2 geom.2.2.2.2.2.1
  have hnB : n<b := geom.2.2.2.2.2.2.1
  have hnN : n<N := lt_trans (shootingN_strictMono a ha.1 (show k∈Iio 1 from geom.2.2.2.1) (show hi∈Iio 1 from geomHi.2.2.2.1) hk.2) hnHi
  have hFa : 0<shootingF b k a ∧ shootingF b k a<1 := ⟨lt_trans (by linarith [geom.1]) geom.2.2.2.2.2.2.2.2.1,geom.2.2.2.2.2.2.2.2.2⟩
  have hAN : A≤N := by linarith [hA.2,ha.2,hl.1]
  obtain ⟨_,hcm,hxin,hstart,_,_⟩ := clipped_shooting_family_coordinates Z A N a b H c k η hb hA.1 hAN hl.2 hη hFa hZ
  obtain ⟨d,hd,hdep⟩ := clipped_shooting_departure_inside Z A N a b l n H c η k hb hA ha ⟨han,hnN⟩ hl.2
    (lt_trans hl.1 hl.2) hη hf hFa hZ
  obtain ⟨hi',A',N',W,hkhi,hsthi,hhi',hA'0,hA'a,hnHi',hN'b,hW,hEsc,hRet⟩ :=
    critical_connection_global_outcomes a b l H c η kstar k hb ha (lt_trans hl.1 hl.2) hab hη hf hstar hk'
  have geomHi' := shooting_parameter_geometry a b l hi' ha (lt_trans hl.1 hl.2) hb.2 hab hhi'
  have hnN' : n<N' := lt_trans (shootingN_strictMono a ha.1 (show k∈Iio 1 from geom.2.2.2.1) (show hi'∈Iio 1 from geomHi'.2.2.2.1) hkhi) hnHi'
  have hA'N' : A'≤N' := le_of_lt (lt_trans hA'a (lt_trans han hnN'))
  obtain ⟨_,hcm',hxin',hstart',_,_⟩ := clipped_shooting_family_coordinates W A' N' a b H c k η hb hA'0 hA'N' hN'b hη hFa hW
  obtain ⟨d',hd',hdep'⟩ := clipped_shooting_departure_inside W A' N' a b l n H c η k hb ⟨hA'0,hA'a⟩ ha ⟨han,hnN'⟩ hN'b
    (lt_trans hl.1 hl.2) hη hf hFa hW
  have h0 : Z k 0=W k 0 := (hZ k).1.trans (hW k).1.symm
  have hE := fun h=>robust_escape_first_contact (fun t=>(Z k t).2) a n han hcm hstart.1 ⟨d,hd,hdep⟩ h
  have hR := fun h=>robust_return_first_contact (fun t=>(Z k t).2) a n han hcm hstart.1 ⟨d,hd,hdep⟩ h
  have hE' := fun h=>robust_escape_first_contact (fun t=>(W k t).2) a n han hcm' hstart'.1 ⟨d',hd',hdep'⟩ h
  have hR' := fun h=>robust_return_first_contact (fun t=>(W k t).2) a n han hcm' hstart'.1 ⟨d',hd',hdep'⟩ h
  have hzC (T : ℝ) (h : ∀ t∈Icc 0 T,(Z k t).2∈Icc a n) :
      ∀ t∈Icc 0 T,(Z k t).1∈Icc (0:ℝ) 1 ∧ (Z k t).2∈Icc a n :=
    fun t ht=>⟨⟨(hxin t ht.1).1.le,(hxin t ht.1).2.le⟩,h t ht⟩
  have hwC (T : ℝ) (h : ∀ t∈Icc 0 T,(W k t).2∈Icc a n) :
      ∀ t∈Icc 0 T,(W k t).1∈Icc (0:ℝ) 1 ∧ (W k t).2∈Icc a n :=
    fun t ht=>⟨⟨(hxin' t ht.1).1.le,(hxin' t ht.1).2.le⟩,h t ht⟩
  have hconf (heq : k=kstar) : ∀ t>0,(W k t).2∈Ioo a n := by
    have hh := critical_connection_agrees_common_family W A' N' a b l H c η hi' k hb ha (lt_trans hl.1 hl.2) hab hη
      ⟨hA'0,hA'a⟩ ⟨hnHi',hN'b⟩ hhi' ⟨hk'.1,hkhi⟩ hW (by rw [heq]; exact hstar)
    exact hh.2
  have hconfC (heq : k=kstar) (T : ℝ) : ∀ t∈Icc 0 T,(W k t).2∈Icc a n := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h|h
    · have h0' : (W k 0).2=a := hstart'.1
      rw [←h,h0']; exact ⟨le_rfl,han.le⟩
    · exact Ioo_subset_Icc_self (hconf heq t h)
  constructor
  · intro h
    obtain ⟨E,hE0,hEn,hEint,hEC⟩ := hE h
    by_contra hn
    push Not at hn
    rcases eq_or_lt_of_le hn with heq|hgt
    · exact clipped_contact_vs_confined_impossible (Z k) (W k) A N A' N' a n b H c k η E hb
        ⟨hA.1,hA.2.le⟩ ⟨hA'0,hA'a.le⟩ ⟨han,hnN.le,hl.2⟩ ⟨hnN'.le,hN'b⟩ hη h0 (hZ k).2 (hW k).2
        hE0 (Or.inl hEn) (hzC E hEC) (hwC E (hconfC heq.symm E)) (hconf heq.symm E hE0)
    · obtain ⟨R,hR0,hRa,hRint,hRC⟩ := hR' (hRet hgt)
      exact clipped_opposite_contacts_impossible (Z k) (W k) A N A' N' a n b H c k η E R hb
        ⟨hA.1,hA.2.le⟩ ⟨hA'0,hA'a.le⟩ ⟨han,hnN.le,hl.2⟩ ⟨hnN'.le,hN'b⟩ hη h0 (hZ k).2 (hW k).2
        hE0 hR0 hEn hRa hEint hRint (hzC E hEC) (hwC R hRC)
  · intro h
    obtain ⟨R,hR0,hRa,hRint,hRC⟩ := hR h
    by_contra hn
    push Not at hn
    rcases eq_or_lt_of_le hn with heq|hlt
    · exact clipped_contact_vs_confined_impossible (Z k) (W k) A N A' N' a n b H c k η R hb
        ⟨hA.1,hA.2.le⟩ ⟨hA'0,hA'a.le⟩ ⟨han,hnN.le,hl.2⟩ ⟨hnN'.le,hN'b⟩ hη h0 (hZ k).2 (hW k).2
        hR0 (Or.inr hRa) (hzC R hRC) (hwC R (hconfC heq R)) (hconf heq R hR0)
    · obtain ⟨E,hE0,hEn,hEint,hEC⟩ := hE' (hEsc hlt)
      exact clipped_opposite_contacts_impossible (W k) (Z k) A' N' A N a n b H c k η E R hb
        ⟨hA'0,hA'a.le⟩ ⟨hA.1,hA.2.le⟩ ⟨han,hnN'.le,hN'b⟩ ⟨hnN.le,hl.2⟩ hη h0.symm (hW k).2 (hZ k).2
        hE0 hR0 hEn hRa hEint hRint (hwC E hEC) (hzC R hRC)

end
end ViramelisIV
#print axioms ViramelisIV.clipped_opposite_contacts_impossible
#print axioms ViramelisIV.clipped_contact_vs_confined_impossible
#print axioms ViramelisIV.clipped_family_exit_side_order