module
public import OrientedOpenOutcomes

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem oriented_open_outcomes_partition (escape ret conn : Set ℝ) (L R k : ℝ)
    (he : IsOpen escape) (hr : IsOpen ret) (hed : Disjoint escape ret)
    (htri : Ioo L R ⊆ escape ∪ ret ∪ conn)
    (hor : ∀ q∈Ioo L R, q∈conn → ∃ δ>0,
      (∀ j∈Ioo (q-δ) q,j∈Ioo L R → j∈escape) ∧
      (∀ j∈Ioo q (q+δ),j∈Ioo L R → j∈ret))
    (hk : k∈Ioo L R) (hkC : k∈conn) :
    (∀ j∈Ioo L k,j∈escape) ∧ (∀ j∈Ioo k R,j∈ret) := by
  obtain ⟨δ,hδ,hl,hr'⟩ := hor k hk hkC
  have hn := oriented_open_outcomes_no_reverse escape ret conn L R
  have hleft : ∀ q∈Ioo L R,q∈conn → ∃ δ>0,∀ j∈Ioo (q-δ) q,j∈Ioo L R → j∈escape := by
    intro q hq hqC
    obtain ⟨d,hd,hL,_⟩ := hor q hq hqC
    exact ⟨d,hd,hL⟩
  have huniq := oriented_open_outcomes_unique escape ret conn L R he hr hed htri hor
  constructor
  · intro j hj
    have hjI : j∈Ioo L R := ⟨hj.1,lt_trans hj.2 hk.2⟩
    rcases htri hjI with (h|h)|h
    · exact h
    · let q:=k-min (δ/2) ((k-j)/2)
      have hd : 0<min (δ/2) ((k-j)/2) := lt_min (by positivity) (by linarith [hj.2])
      have hjq : j<q := by unfold q; linarith [min_le_right (δ/2) ((k-j)/2)]
      have hqk : q<k := by unfold q; linarith
      have hqI : q∈Ioo L R := ⟨lt_trans hj.1 hjq,lt_trans hqk hk.2⟩
      have hqE : q∈escape := hl q ⟨by unfold q; linarith [min_le_left (δ/2) ((k-j)/2)],hqk⟩ hqI
      exact False.elim (hn j q he hr hed htri hleft hjI hqI hjq h hqE)
    · exact False.elim ((ne_of_lt hj.2) (huniq j hjI k hk h hkC))
  · intro j hj
    have hjI : j∈Ioo L R := ⟨lt_trans hk.1 hj.1,hj.2⟩
    rcases htri hjI with (h|h)|h
    · let q:=k+min (δ/2) ((j-k)/2)
      have hd : 0<min (δ/2) ((j-k)/2) := lt_min (by positivity) (by linarith [hj.1])
      have hqj : q<j := by unfold q; linarith [min_le_right (δ/2) ((j-k)/2)]
      have hkq : k<q := by unfold q; linarith
      have hqI : q∈Ioo L R := ⟨lt_trans hk.1 hkq,lt_trans hqj hj.2⟩
      have hqR : q∈ret := hr' q ⟨hkq,by unfold q; linarith [min_le_left (δ/2) ((j-k)/2)]⟩ hqI
      exact False.elim (hn q j he hr hed htri hleft hqI hjI hqj hqR h)
    · exact h
    · exact False.elim ((ne_of_gt hj.1) (huniq j hjI k hk h hkC))

end
end ViramelisIV
#print axioms ViramelisIV.oriented_open_outcomes_partition
