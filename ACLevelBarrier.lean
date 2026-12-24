module
public import ACFirstActiveLevel
public import ACXSmooth

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_active_level_no_downcross (a b c k η s r : ℝ) (x m B : ℝ→ℝ)
    (har : a<r) (hη : 0<η)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hstart : r<m s)
    (hpos : ∀ t≥s,0<activeB b k (x t) r) :
    ∀ t≥s,r<m t := by
  intro T hT
  by_contra hn
  push Not at hn
  have hst : s<T := lt_of_le_of_ne hT (by intro h; linarith [h ▸ hstart,hn])
  obtain ⟨_,hmAc,_⟩:=hsol.2 T hT
  obtain ⟨v,hv,hmv,hbefore⟩:=ac_first_wall_contact m s T r hst hmAc hstart hn
  have hnon := ac_first_active_level_approach_nonpositive a b c k η s v r x m B har hη hv.1 hsol hmv hbefore
  exact (not_lt_of_ge hnon) (hpos v hv.1.le)

theorem ac_wall_positive_eventually_clear (a b c k η s p : ℝ) (x m B : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hη : 0<η)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hbound : ∀ t≥s,a≤m t) (hx : ∀ t≥s,x t≤p)
    (hp : 0<activeB b k p a) :
    ∃ t≥s,∀ u≥t,a<m u := by
  have hpos (t : ℝ) (ht : s≤t) : 0<activeB b k (x t) a := by
    unfold activeB at *
    nlinarith [mul_nonneg (sub_nonneg.mpr (hx t ht)) (sub_nonneg.mpr hab.le)]
  have hex : ∃ t≥s,a<m t := by
    by_contra hn
    push Not at hn
    have he (t : ℝ) (ht : s≤t) : m t=a := le_antisymm (hn t ht) (hbound t ht)
    let T:=s+1
    have hT : s≤T := by unfold T; linarith
    obtain ⟨_,hmAc,hd⟩:=hsol.2 T hT
    let D:=η*M a*activeB b k p a
    have hD : 0<D := mul_pos (mul_pos hη (mul_pos ha.1 (sub_pos.mpr ha.2))) hp
    have hder : ∀ᵐ u ∂volume,u∈Icc s T → D≤deriv m u := by
      filter_upwards [hd] with u hu
      intro hu'
      obtain ⟨_,hmd,hB⟩:=hu hu'
      have hB' := (hB.2.2 (he u hu'.1)).1
      rw [he u hu'.1] at hB'
      have hh : activeB b k p a≤activeB b k (x u) a := by
        unfold activeB
        nlinarith [mul_nonneg (sub_nonneg.mpr (hx u hu'.1)) (sub_nonneg.mpr hab.le)]
      rw [hmd.deriv,he u hu'.1]
      unfold D
      exact mul_le_mul_of_nonneg_left (le_trans hh hB') (mul_nonneg hη.le (mul_nonneg ha.1.le (sub_nonneg.mpr ha.2.le)))
    have hh:=ac_deriv_lower_bound m s T D hT hmAc hder
    rw [he T hT,he s le_rfl] at hh
    unfold T at hh
    nlinarith
  obtain ⟨t,ht,hm⟩:=hex
  refine ⟨t,ht,?_⟩
  intro T hT
  by_contra hn
  push Not at hn
  have hst : t<T := lt_of_le_of_ne hT (by intro h; linarith [h ▸ hm,hn])
  have hs' := ac_filippov_after_mono a b c k η s t x m B hsol ht
  obtain ⟨_,hmAc,_⟩:=hs'.2 T hT
  obtain ⟨v,hv,hmv,hbefore⟩:=ac_first_wall_contact m t T a hst hmAc hm hn
  have hnon:=ac_first_wall_approach_nonpositive a b c k η t v x m B hη hv.1 hs' hmv hbefore
  exact (not_lt_of_ge hnon) (hpos v (le_trans ht hv.1.le))

end
end ViramelisIV
#print axioms ViramelisIV.ac_active_level_no_downcross
#print axioms ViramelisIV.ac_wall_positive_eventually_clear
