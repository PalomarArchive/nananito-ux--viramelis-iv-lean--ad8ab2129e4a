module
public import PhysicalGraphSign

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem physical_graph_section_comparison (x m G : ℝ→ℝ) (s t b l n H c k η d : ℝ)
    (hst : s≤t) (hb : 0<b ∧ b<1) (hl : 0<l ∧ l<n ∧ n<b) (hη : 0<η)
    (hf : activeF b H c l=0)
    (hstate : ∀ z∈Icc s t,(0<x z ∧ x z<1) ∧ m z∈Icc l n)
    (hxd : ∀ z∈Icc s t,HasDerivAt x (X (x z)*shootingG b H c η (m z)) z)
    (hmd : ∀ z∈Icc s t,HasDerivAt m (shootingW b k x m z) z)
    (hu : 1-x s<d)
    (hG : ∀ u∈Ioo 0 d,l<G u ∧ G u<n ∧ HasDerivAt G
      (-(shootingF b k (G u)-(1-u))/(X (1-u)*shootingG b H c η (G u))) u) :
    (∀ z∈Icc s t,1-x z∈Ioo 0 d) ∧
    (G (1-x s)<m s → ∀ z∈Icc s t,G (1-x z)<m z) ∧
    (m s<G (1-x s) → ∀ z∈Icc s t,m z<G (1-x z)) := by
  have hU : ∀ z∈Icc s t,1-x z∈Ioo 0 d := by
    intro z hz
    refine ⟨sub_pos.mpr (hstate z hz).1.2,?_⟩
    have hmono : 1-x z≤1-x s := by
      rcases eq_or_lt_of_le hz.1 with h|h
      · rw [←h]
      · apply derivative_nonpositive_endpoint (fun u=>1-x u)
          (fun u=>-(X (x u)*shootingG b H c η (m u))) s z h
        · intro u hu
          exact (hxd u ⟨hu.1,le_trans hu.2 hz.2⟩).const_sub 1 |>.continuousAt |>.continuousWithinAt
        · intro u hu
          exact (hxd u ⟨hu.1.le,le_trans hu.2.le hz.2⟩).const_sub 1
        · intro u hu
          have hh := hstate u ⟨hu.1.le,le_trans hu.2.le hz.2⟩
          apply neg_nonpos.mpr
          unfold X
          have hg : 0≤shootingG b H c η (m u) := by
            rcases eq_or_lt_of_le hh.2.1 with he|he
            · rw [←he]
              unfold shootingG
              rw [hf,zero_div]
            · exact ((shooting_g_sign b H c η (m u) l hb hη ⟨lt_trans hl.1 he,lt_of_le_of_lt hh.2.2 hl.2.2⟩
                ⟨hl.1,lt_trans hl.2.1 hl.2.2⟩ hf).2.1.mpr he).le
          exact mul_nonneg (mul_nonneg hh.1.1.le (sub_nonneg.mpr hh.1.2.le)) hg
    exact lt_of_le_of_lt hmono hu
  exact ⟨hU,physical_graph_difference_sign x m G s t b l n H c k η d hst hb hl hη hf
    (fun z hz=>⟨(hstate z hz).1,(hstate z hz).2,hU z hz⟩) hxd hmd hG⟩

end
end ViramelisIV
#print axioms ViramelisIV.physical_graph_section_comparison
