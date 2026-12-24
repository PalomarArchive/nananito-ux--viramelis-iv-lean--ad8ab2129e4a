module
public import ShootingGlobalPartition
public import RightODEUnique

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem robust_escape_first_contact (m : ℝ→ℝ) (a n : ℝ)
    (han : a<n) (hc : Continuous m) (h0 : m 0=a)
    (hdep : ∃ d>0,∀ t∈Ioc 0 d,m t∈Ioo a n)
    (h : ∃ T>0,n<m T ∧ ∀ t∈Ioc 0 T,a<m t) :
    ∃ T>0,m T=n ∧ (∀ t∈Ioo 0 T,m t∈Ioo a n) ∧ (∀ t∈Icc 0 T,m t∈Icc a n) := by
  obtain ⟨d,hd,hdep⟩ := hdep
  obtain ⟨T,hT,hE,hstay⟩ := h
  have hdT : d<T := by by_contra hn; push Not at hn; exact (not_lt_of_ge hE.le) (hdep T ⟨hT,hn⟩).2
  obtain ⟨t,ht,htm,hbefore⟩ := shooting_first_boundary_contact m 0 d a n hc hd hdep ⟨T,hdT.le,Or.inr hE.le⟩
  have htT : t≤T := by by_contra hn; push Not at hn; exact (not_lt_of_ge hE.le) (hbefore T ⟨hT,hn⟩).2
  have htn : m t=n := htm.resolve_left (ne_of_gt (hstay t ⟨lt_trans hd ht,htT⟩))
  refine ⟨t,lt_trans hd ht,htn,hbefore,?_⟩
  intro z hz
  rcases eq_or_lt_of_le hz.1 with h|h
  · rw [←h,h0]; exact ⟨le_rfl,han.le⟩
  · rcases eq_or_lt_of_le hz.2 with he|he
    · rw [he,htn]; exact ⟨han.le,le_rfl⟩
    · exact Ioo_subset_Icc_self (hbefore z ⟨h,he⟩)

theorem robust_return_first_contact (m : ℝ→ℝ) (a n : ℝ)
    (han : a<n) (hc : Continuous m) (h0 : m 0=a)
    (hdep : ∃ d>0,∀ t∈Ioc 0 d,m t∈Ioo a n)
    (h : ∃ T>0,m T<a ∧ ∀ t∈Icc 0 T,m t<n) :
    ∃ T>0,m T=a ∧ (∀ t∈Ioo 0 T,m t∈Ioo a n) ∧ (∀ t∈Icc 0 T,m t∈Icc a n) := by
  obtain ⟨d,hd,hdep⟩ := hdep
  obtain ⟨T,hT,hR,hstay⟩ := h
  have hdT : d<T := by by_contra hn; push Not at hn; exact (not_lt_of_ge hR.le) (hdep T ⟨hT,hn⟩).1
  obtain ⟨t,ht,htm,hbefore⟩ := shooting_first_boundary_contact m 0 d a n hc hd hdep ⟨T,hdT.le,Or.inl hR.le⟩
  have htT : t≤T := by by_contra hn; push Not at hn; exact (not_lt_of_ge hR.le) (hbefore T ⟨hT,hn⟩).1
  have hta : m t=a := htm.resolve_right (ne_of_lt (hstay t ⟨(lt_trans hd ht).le,htT⟩))
  refine ⟨t,lt_trans hd ht,hta,hbefore,?_⟩
  intro z hz
  rcases eq_or_lt_of_le hz.1 with h|h
  · rw [←h,h0]; exact ⟨le_rfl,han.le⟩
  · rcases eq_or_lt_of_le hz.2 with he|he
    · rw [he,hta]; exact ⟨le_rfl,han.le⟩
    · exact Ioo_subset_Icc_self (hbefore z ⟨h,he⟩)

theorem clipped_solutions_agree_in_strip
    (Z W : ℝ→ℝ×ℝ) (A N A' N' a n b H c k η T : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<A ∧ A≤a) (ha' : 0<A' ∧ A'≤a)
    (hn : a≤n ∧ n≤N ∧ N<b) (hn' : n≤N' ∧ N'<b) (hη : 0<η)
    (h0 : Z 0=W 0)
    (hZ : ∀ t,HasDerivAt Z (clippedShootingField A N b H c k η (Z t)) t)
    (hW : ∀ t,HasDerivAt W (clippedShootingField A' N' b H c k η (W t)) t)
    (hZS : ∀ t∈Icc 0 T,(Z t).1∈Icc (0:ℝ) 1 ∧ (Z t).2∈Icc a n)
    (hWS : ∀ t∈Icc 0 T,(W t).1∈Icc (0:ℝ) 1 ∧ (W t).2∈Icc a n) :
    ∀ t∈Icc 0 T,Z t=W t := by
  let F:=clippedShootingField a n b H c k η
  have ha0 : 0<a := lt_of_lt_of_le ha.1 ha.2
  obtain ⟨K,L,hLip,_⟩ := clampRect_extension (shootingVector b H c k η) a n hn.1
    (shootingVector_contDiffOn b H c k η a n hb ha0 (lt_of_le_of_lt hn.2.1 hn.2.2) hη)
  have hcZ : Continuous Z := continuous_iff_continuousAt.mpr fun t=>(hZ t).continuousAt
  have hcW : Continuous W := continuous_iff_continuousAt.mpr fun t=>(hW t).continuousAt
  have hDZ (t : ℝ) (ht : t∈Icc 0 T) : HasDerivAt Z (F (Z t)) t := by
    have hh := hZ t
    unfold F clippedShootingField at *
    rw [Function.comp_apply,clampRect_eq A N _ ⟨(hZS t ht).1,⟨le_trans ha.2 (hZS t ht).2.1,le_trans (hZS t ht).2.2 hn.2.1⟩⟩] at hh
    rwa [Function.comp_apply,clampRect_eq a n _ (hZS t ht)]
  have hDW (t : ℝ) (ht : t∈Icc 0 T) : HasDerivAt W (F (W t)) t := by
    have hh := hW t
    unfold F clippedShootingField at *
    rw [Function.comp_apply,clampRect_eq A' N' _ ⟨(hWS t ht).1,⟨le_trans ha'.2 (hWS t ht).2.1,le_trans (hWS t ht).2.2 hn'.1⟩⟩] at hh
    rwa [Function.comp_apply,clampRect_eq a n _ (hWS t ht)]
  have h := right_lipschitz_ode_unique F K (fun t=>(Z t).1) (fun t=>(Z t).2) (fun t=>(W t).1) (fun t=>(W t).2) 0 T hLip
    hcZ.fst hcZ.snd hcW.fst hcW.snd (Prod.mk.inj h0)
    (fun t ht=>((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hDZ t (Ioo_subset_Icc_self ht))).hasDerivWithinAt)
    (fun t ht=>((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hDZ t (Ioo_subset_Icc_self ht))).hasDerivWithinAt)
    (fun t ht=>((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hDW t (Ioo_subset_Icc_self ht))).hasDerivWithinAt)
    (fun t ht=>((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hDW t (Ioo_subset_Icc_self ht))).hasDerivWithinAt)
  intro t ht
  exact Prod.ext (h t ht).1 (h t ht).2

end
end ViramelisIV
#print axioms ViramelisIV.robust_escape_first_contact
#print axioms ViramelisIV.robust_return_first_contact
#print axioms ViramelisIV.clipped_solutions_agree_in_strip