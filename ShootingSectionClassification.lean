module
public import PhysicalGraphSectionComparison
public import PhysicalConnectionGraph
public import ShootingAboveBetween

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem first_lower_middle_contact (m : ℝ→ℝ) (s t l : ℝ)
    (hst : s<t) (hc : Continuous m) (hs : l<m s) (ht : m t<l) :
    ∃ T∈Ioc s t,m T=l ∧ ∀ z∈Icc s T,l≤m z := by
  obtain ⟨z,hz,hzl⟩ := intermediate_value_Icc' hst.le hc.continuousOn (show l∈Icc (m t) (m s) from ⟨ht.le,hs.le⟩)
  let A:=Icc s t ∩ m ⁻¹' ({l}:Set ℝ)
  have hcA : IsCompact A := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨T,hT⟩ := hcA.exists_isLeast ⟨z,hz,hzl⟩
  have hTl : m T=l := hT.1.2
  have hTs : s<T := lt_of_le_of_ne hT.1.1.1 (by intro h; rw [←h] at hTl; linarith)
  refine ⟨T,⟨hTs,hT.1.1.2⟩,hTl,?_⟩
  intro u hu
  by_contra hn
  push Not at hn
  obtain ⟨v,hv,hvl⟩ := intermediate_value_Icc' hu.1 hc.continuousOn (show l∈Icc (m u) (m s) from ⟨hn.le,hs.le⟩)
  have hvT : v≤T := le_trans hv.2 hu.2
  have hvT' : v<T := lt_of_le_of_ne hvT (by
    intro h
    have huT : u≤T := hu.2
    rw [←h] at huT hTl
    have he : u=v := le_antisymm huT hv.2
    rw [he] at hn
    linarith)
  have hh := hT.2 (show v∈A from ⟨⟨hv.1,le_trans hvT hT.1.1.2⟩,hvl⟩)
  exact (not_le_of_gt hvT') hh

theorem shooting_section_side_classification (x m G : ℝ→ℝ) (S a b l n H c k η d : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b) (hη : 0<η)
    (hk : k<shootingK0 b) (hf : activeF b H c l=0) (hFn : shootingF b k n=1)
    (hFa : 0<shootingF b k a) (hFl : shootingF b k l<1)
    (hS : 0<S) (hstart : m 0=a ∧ x 0=shootingF b k a) (hcm : Continuous m)
    (hstate : ∀ t≥0,m t∈Icc a n → 0<x t ∧ x t<1)
    (hxd : ∀ t≥0,m t∈Icc a n → HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,m t∈Icc a n → HasDerivAt m (shootingW b k x m t) t)
    (hms : l<m S ∧ m S<n) (hu : 1-x S<d)
    (hGlim : Tendsto G (𝓝[>] 0) (𝓝 n))
    (hG : ∀ u∈Ioo 0 d,l<G u ∧ G u<n ∧ HasDerivAt G
      (-(shootingF b k (G u)-(1-u))/(X (1-u)*shootingG b H c η (G u))) u)
    (htri :
      (∃ t>S,m t=n ∧ ∀ z∈Icc 0 t,m z∈Icc a n) ∨
      (∃ t>S,m t=a ∧ ∀ z∈Icc 0 t,m z∈Icc a n) ∨
      (Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 n) ∧ ∀ z≥0,m z∈Icc a n)) :
    (G (1-x S)<m S → ∃ t>S,m t=n ∧ ∀ z∈Icc 0 t,m z∈Icc a n) ∧
    (m S<G (1-x S) → ∃ t>S,m t=a ∧ ∀ z∈Icc 0 t,m z∈Icc a n) := by
  have hL : 0<l ∧ l<n ∧ n<b := ⟨lt_trans ha.1 ha.2,hl⟩
  have hsub (t : ℝ) (ht : S≤t) : Icc S t ⊆ Icc (0:ℝ) t := fun z hz=>⟨le_trans hS.le hz.1,hz.2⟩
  have hcompare (t : ℝ) (ht : S≤t) (hclosed : ∀ z∈Icc 0 t,m z∈Icc a n)
      (hmiddle : ∀ z∈Icc S t,m z∈Icc l n) :=
    physical_graph_section_comparison x m G S t b l n H c k η d ht hb hL hη hf
      (fun z hz=>⟨hstate z (le_trans hS.le hz.1) (hclosed z (hsub t ht hz)),hmiddle z hz⟩)
      (fun z hz=>hxd z (le_trans hS.le hz.1) (hclosed z (hsub t ht hz)))
      (fun z hz=>hmd z (le_trans hS.le hz.1) (hclosed z (hsub t ht hz))) hu hG
  have habove (t : ℝ) (ht : S≤t) (hmT : l<m t) (hclosed : ∀ z∈Icc 0 t,m z∈Icc a n) :
      ∀ z∈Icc S t,m z∈Icc l n := by
    have h1 := shooting_height_stays_above_between x m S t a b l H c k η hb ha (lt_trans hl.1 hl.2) hη hk hf hFa hFl hS.le ht hstart
      (fun z hz=>⟨hstate z hz.1 (hclosed z hz),(hclosed z hz).1,lt_of_le_of_lt (hclosed z hz).2 hl.2⟩)
      (fun z hz=>hxd z hz.1 (hclosed z hz)) (fun z hz=>hmd z hz.1 (hclosed z hz)) hms.1 hmT
    exact fun z hz=>⟨(h1 z hz).le,(hclosed z (hsub t ht hz)).2⟩
  have hconn : (Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 n) ∧ ∀ z≥0,m z∈Icc a n) →
      m S=G (1-x S) := by
    intro ⟨hxlim,hmlim,hclosed⟩
    have he : ∀ᶠ t in atTop,l<m t := hmlim (Ioi_mem_nhds hl.1)
    obtain ⟨T,hT⟩ := eventually_atTop.mp he
    have hmAll (t : ℝ) (ht : S≤t) : m t∈Icc l n := by
      let U:=max T t
      have hU : S≤U := le_trans ht (le_max_right _ _)
      exact habove U hU (hT U (le_max_left _ _)) (fun z hz=>hclosed z hz.1) t ⟨ht,le_max_right _ _⟩
    have hU (t : ℝ) (ht : S≤t) : 1-x t∈Ioo 0 d :=
      (hcompare t ht (fun z hz=>hclosed z hz.1) (fun z hz=>hmAll z hz.1)).1 t ⟨ht,le_rfl⟩
    obtain ⟨U,hU0,hUeq⟩ := physical_connection_eventually_on_graph x m G S b l n H c k η d hb hL hη hk hf hFn
      (fun t ht=>⟨hstate t (le_trans hS.le ht) (hclosed t (le_trans hS.le ht)),hmAll t ht,hU t ht⟩)
      (fun t ht=>hxd t (le_trans hS.le ht) (hclosed t (le_trans hS.le ht)))
      (fun t ht=>hmd t (le_trans hS.le ht) (hclosed t (le_trans hS.le ht))) hxlim hmlim hGlim hG
    have hcmp := hcompare U hU0 (fun z hz=>hclosed z hz.1) (fun z hz=>hmAll z hz.1)
    have hEq := hUeq U le_rfl
    rcases lt_trichotomy (m S) (G (1-x S)) with h|h|h
    · have hh:=hcmp.2.2 h U ⟨hU0,le_rfl⟩
      linarith
    · exact h
    · have hh:=hcmp.2.1 h U ⟨hU0,le_rfl⟩
      linarith
  constructor
  · intro hs
    rcases htri with h|h|h
    · exact h
    · obtain ⟨t,ht,hmT,hclosed⟩ := h
      obtain ⟨U,hU,hmU,hmAbove⟩ := first_lower_middle_contact m S t l ht hcm hms.1 (by rw [hmT]; exact ha.2)
      have hU' : S≤U := hU.1.le
      have hcmp := hcompare U hU' (fun z hz=>hclosed z ⟨hz.1,le_trans hz.2 hU.2⟩)
        (fun z hz=>⟨hmAbove z hz,(hclosed z ⟨le_trans hS.le hz.1,le_trans hz.2 hU.2⟩).2⟩)
      have hh := hcmp.2.1 hs U ⟨hU',le_rfl⟩
      have hh' := (hG _ (hcmp.1 U ⟨hU',le_rfl⟩)).1
      linarith
    · exact False.elim ((ne_of_gt hs) (hconn h))
  · intro hs
    rcases htri with h|h|h
    · obtain ⟨t,ht,hmT,hclosed⟩ := h
      have hmAbove := habove t ht.le (by rw [hmT]; exact hl.1) hclosed
      have hcmp := hcompare t ht.le hclosed hmAbove
      have hh := hcmp.2.2 hs t ⟨ht.le,le_rfl⟩
      have hh' := (hG _ (hcmp.1 t ⟨ht.le,le_rfl⟩)).2.1
      linarith
    · exact h
    · exact False.elim ((ne_of_lt hs) (hconn h))

end
end ViramelisIV
#print axioms ViramelisIV.first_lower_middle_contact
#print axioms ViramelisIV.shooting_section_side_classification
