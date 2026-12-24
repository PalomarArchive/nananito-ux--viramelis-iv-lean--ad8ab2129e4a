module
public import SlideToKnownCycle

@[expose] public section


open Set Filter MeasureTheory
namespace ViramelisIV
noncomputable section

theorem ac_periodic_reference_is_ac (a b H c k η P s : ℝ) (Y N C : ℝ→ℝ)
    (ha : 0<a) (hb : 0<b ∧ b<1) (hη : 0<η)
    (hper : slidingPeriodicSolution a b H c k η P Y N C) :
    interiorACFilippovAfter a b c k η s Y N C := by
  apply right_filippov_is_ac a b c k η s Y N C ha hb hη
  refine ⟨hper.2.1,hper.2.2.1,?_,fun t _=>hper.2.2.2.2.2.1 t,fun t _=>hper.2.2.2.2.2.2.1 t,fun t _=>hper.2.2.2.2.2.2.2.1 t⟩
  intro t _
  obtain ⟨h1,h2,h3,h4⟩:=hper.2.2.2.2.1 t
  exact ⟨⟨h1,h2⟩,lt_of_lt_of_le ha h3,lt_trans h4 hb.2⟩

theorem ac_wall_to_cycle (a b H c k η P s : ℝ) (Y N C x m B : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η) (hc : 0<c)
    (hI : 0 < inactiveB k a) (hper : slidingPeriodicSolution a b H c k η P Y N C)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hm : m s=a) (hstart : (1/2-k*a)/(b-a)<x s) :
    ∃ T>s, m T=a ∧ x T=(1/2-k*a)/(b-a) ∧ ∀ t≥T,x (t+P)=x t ∧ m (t+P)=m t := by
  obtain ⟨T,y,n,D,hT,href,hy,hn,hnT,hyT,hperiod⟩:=slide_to_known_cycle a b c k η P s (x s) Y N C
    ha hab hb hη hc hI (hsol.1 s le_rfl).1 hper hstart
  have he := ac_matches_right_filippov a b c k η s x m B y n D ha.1 hab hb hη hsol href hy.symm (hm.trans hn.symm)
  refine ⟨T,hT,(he T hT.le).2.trans hnT,(he T hT.le).1.trans hyT,?_⟩
  intro t ht
  have htS : s≤t := le_trans hT.le ht
  have htP : s≤t+P := le_trans htS (le_add_of_nonneg_right hper.1.le)
  exact ⟨(he (t+P) htP).1.trans ((hperiod t ht).1.trans (he t htS).1.symm),
    (he (t+P) htP).2.trans ((hperiod t ht).2.trans (he t htS).2.symm)⟩

theorem ac_near_strict_wall_to_cycle (a b H c k η P z : ℝ) (Y N C : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η) (hc : 0<c)
    (hI : 0 < inactiveB k a) (hper : slidingPeriodicSolution a b H c k η P Y N C)
    (hA : activeB b k z a<0) :
    ∃ r>0,∀ (x m B : ℝ→ℝ) (s : ℝ),interiorACFilippovAfter a b c k η s x m B →
      |x s-z|<r → |m s-a|<r →
      ∃ T>s, m T=a ∧ x T=(1/2-k*a)/(b-a) ∧ ∀ t≥T,x (t+P)=x t ∧ m (t+P)=m t := by
  obtain ⟨r,hr,hcap⟩:=ac_wall_capture_neighborhood a b c k η z ha hb hη hA hI
  refine ⟨r,hr,?_⟩
  intro x m B s hsol hx hm
  obtain ⟨t,ht,he,hneg⟩:=hcap x m B s hsol hx hm
  have hs : (1/2-k*a)/(b-a)<x t := by
    apply (div_lt_iff₀ (sub_pos.mpr hab)).mpr
    unfold activeB at hneg
    linarith
  obtain ⟨T,hT,hrest⟩ := ac_wall_to_cycle a b H c k η P t Y N C x m B ha hab hb hη hc hI hper
    (ac_filippov_after_mono a b c k η s t x m B hsol ht) he hs
  exact ⟨T,lt_of_le_of_lt ht hT,hrest⟩

end
end ViramelisIV
#print axioms ViramelisIV.ac_periodic_reference_is_ac
#print axioms ViramelisIV.ac_wall_to_cycle
#print axioms ViramelisIV.ac_near_strict_wall_to_cycle
