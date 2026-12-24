module
public import SlideToRightReference
public import ACActiveSegmentMatch

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem shift_right_solution (a b c k η s : ℝ) (Y N C : ℝ→ℝ)
    (href : interiorFilippovAfter a b c k η 0 Y N C) :
    interiorFilippovAfter a b c k η s (fun t=>Y (t-s)) (fun t=>N (t-s)) (fun t=>C (t-s)) := by
  refine ⟨href.1.comp (continuous_id.sub continuous_const),href.2.1.comp (continuous_id.sub continuous_const),?_,?_,?_,?_⟩
  · intro t ht
    exact href.2.2.1 (t-s) (sub_nonneg.mpr ht)
  · intro t ht
    exact shift_right_derivative Y s t _ (href.2.2.2.1 (t-s) (sub_nonneg.mpr ht))
  · intro t ht
    exact shift_right_derivative N s t _ (href.2.2.2.2.1 (t-s) (sub_nonneg.mpr ht))
  · intro t ht
    exact href.2.2.2.2.2 (t-s) (sub_nonneg.mpr ht)

theorem ac_wall_to_right_reference (a b c k η s : ℝ) (Y N C x m B : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η) (hc : 0<c)
    (hI : 0 < inactiveB k a) (href : interiorFilippovAfter a b c k η 0 Y N C)
    (hY : Y 0=(1/2-k*a)/(b-a)) (hN : N 0=a)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hm : m s=a) (hstart : (1/2-k*a)/(b-a)≤x s) :
    ∃ T≥s,m T=a ∧ x T=(1/2-k*a)/(b-a) ∧ ∀ t≥T,x t=Y (t-T) ∧ m t=N (t-T) := by
  rcases eq_or_lt_of_le hstart with he|hl
  · have href' := shift_right_solution a b c k η s Y N C href
    have hh := ac_matches_right_filippov a b c k η s x m B (fun t=>Y (t-s)) (fun t=>N (t-s)) (fun t=>C (t-s)) ha.1 hab hb hη hsol href'
      (by rw [sub_self,hY,he]) (by rw [sub_self,hN,hm])
    exact ⟨s,le_rfl,hm,he.symm,hh⟩
  · obtain ⟨T,y,n,D,hT,href',hy,hn,hnT,hyT,hmatch⟩:=slide_to_right_reference a b c k η s (x s) Y N C ha hab hb hη hc hI
      (hsol.1 s le_rfl).1 href hY hN hl
    have he := ac_matches_right_filippov a b c k η s x m B y n D ha.1 hab hb hη hsol href' hy.symm (hm.trans hn.symm)
    refine ⟨T,hT.le,(he T hT.le).2.trans hnT,(he T hT.le).1.trans hyT,?_⟩
    intro t ht
    exact ⟨(he t (le_trans hT.le ht)).1.trans (hmatch t ht).1,(he t (le_trans hT.le ht)).2.trans (hmatch t ht).2⟩

end
end ViramelisIV
#print axioms ViramelisIV.shift_right_solution
#print axioms ViramelisIV.ac_wall_to_right_reference
