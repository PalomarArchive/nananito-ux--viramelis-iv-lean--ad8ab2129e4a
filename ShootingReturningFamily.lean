module
public import ShootingResize

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem shooting_returning_parameter_family (a b l H c η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hab : 2*b=1+a)
    (hη : 0<η) (hf : activeF b H c l=0) :
    ∃ (A N k : ℝ) (Z : ℝ→ℝ→ℝ×ℝ),
      0<A ∧ A<a ∧ k∈Ioo (shootingDl a l) (shootingK0 b) ∧ shootingN a k<N ∧ N<b ∧
      (∀ j,Z j 0=(shootingF b j a,a) ∧ ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t) ∧
      k∈robustReturn (fun j t=>(Z j t).2) (shootingN a) a := by
  let A:=a/2
  have hA : 0<A ∧ A<a := ⟨div_pos ha.1 (by norm_num),by unfold A; linarith [ha.1]⟩
  have hl' : 0<l ∧ l<b := ⟨lt_trans ha.1 ha.2,hl⟩
  have hlevel : stripPotential b l η l<stripPotential b l η a :=
    strip_potential_strict_min b H c η a l hb hη ⟨ha.1,by linarith⟩ ⟨hl'.1,by linarith⟩ (Or.inr ⟨by linarith,hl⟩) ha.2.ne
  obtain ⟨N,hN,_⟩ := lower_potential_right_level b l η (stripPotential b l η a+1) hb hl' hη (by linarith)
  have hAN : A≤N := by linarith [hA.2,ha.2,hN.1.1]
  obtain ⟨Z,hZ⟩ := clipped_shooting_family_exists A N b H c η a hb hA.1 hAN hN.1.2 hη
  have hk0 : 0<shootingK0 b ∧ shootingK0 b<1 := by
    unfold shootingK0
    exact ⟨div_pos zero_lt_one (mul_pos (by norm_num) hb.1),(div_lt_iff₀ (show 0<2*b from mul_pos (by norm_num) hb.1)).mpr (by linarith [ha.1])⟩
  obtain ⟨ε,hε,hret⟩ := clipped_shooting_near_critical_returns Z A N a b l H c η hb hA ha.2 hN.1 hk0 hab hη hf (by linarith [hN.2]) hZ
  have hDl : shootingDl a l<shootingK0 b := (shooting_Dl_parameters a b l ha hl hb.2 hab).2.1
  have hDN : shootingDl a N<shootingK0 b :=
    (shooting_Dl_parameters a b N ⟨ha.1,lt_trans ha.2 hN.1.1⟩ hN.1.2 hb.2 hab).2.1
  obtain ⟨k,hk,hk'⟩ := exists_between (show max (shootingDl a l) (max (shootingDl a N) (shootingK0 b-ε))<shootingK0 b from
    max_lt hDl (max_lt hDN (by linarith)))
  have hkl : shootingDl a l<k := lt_of_le_of_lt (le_max_left _ _) hk
  have hkN : shootingDl a N<k := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkε : |k-shootingK0 b|<ε := by
    rw [abs_of_neg (sub_neg.mpr hk')]
    have hh := lt_of_le_of_lt (le_trans (le_max_right (shootingDl a N) (shootingK0 b-ε)) (le_max_right (shootingDl a l) _)) hk
    linarith
  obtain ⟨T,hT,hbelow,hstay⟩ := hret k ⟨hkl,hk'⟩ hkε
  have h1 : k<1 := lt_trans hk' hk0.2
  have h2 : N<shootingN a k := by
    unfold shootingDl at hkN
    unfold shootingN
    apply (lt_div_iff₀ (show 0<2*(1-k) by linarith)).mpr
    have hh := (lt_div_iff₀ (show 0<2*N by linarith [hA.1,hAN])).mp (show a/(2*N)>1-k by linarith)
    nlinarith
  have hnb := (shooting_parameter_geometry a b l k ha hl hb.2 hab ⟨hkl,hk'⟩).2.2.2.2.2.2.1
  let N':=(shootingN a k+b)/2
  have hN' : shootingN a k<N' ∧ N'<b := by unfold N'; constructor <;> linarith
  have hNN' : N≤N' := le_of_lt (lt_trans h2 hN'.1)
  obtain ⟨W,hW⟩ := clipped_shooting_family_exists A N' b H c η a hb hA.1 (le_trans hAN hNN') hN'.2 hη
  have hagree := clipped_shooting_resize_agrees Z W A N N' a b H c k η T hb hA.1 hAN hNN' hN'.2 hη hT.le hZ hW
    (fun t ht=>Ioo_subset_Icc_self (hstay t ht))
  refine ⟨A,N',k,W,hA.1,hA.2,⟨hkl,hk'⟩,hN'.1,hN'.2,hW,?_⟩
  refine ⟨T,hT,?_,?_⟩
  · change (W k T).2<a
    rw [←hagree T ⟨hT.le,le_rfl⟩]
    exact hbelow
  · intro t ht
    change (W k t).2<shootingN a k
    rw [←hagree t ht]
    exact lt_trans (hstay t ht).2 h2

end
end ViramelisIV
#print axioms ViramelisIV.shooting_returning_parameter_family
