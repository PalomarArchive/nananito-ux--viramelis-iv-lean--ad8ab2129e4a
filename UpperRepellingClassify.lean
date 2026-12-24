module
public import UpperNoExitLimit

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem upper_repelling_geometry (a b u k : ℝ)
    (ha : 0<a) (hb : 0<b ∧ b<1) (hu : b<u ∧ u<1) (hab : 2*b=1+a)
    (hk : shootingK0 b<k ∧ k<shootingDl a u) :
    0<k ∧ k<1 ∧ 1/2-k*b<0 ∧ b<shootingN a k ∧ shootingN a k<u ∧
      (1-k)*shootingN a k=a/2 ∧ 0<nullcline b k u ∧ nullcline b k u<1 := by
  have hk0 : 0<shootingK0 b := div_pos (by norm_num) (by linarith [hb.1])
  have hkP : 0<k := lt_trans hk0 hk.1
  have hu0 : 0<u := lt_trans hb.1 hu.1
  have hk1 : k<1 := lt_trans hk.2 (by unfold shootingDl; linarith [div_pos ha (show 0<2*u by linarith)])
  have hkb := (div_lt_iff₀ (show 0<2*b by linarith [hb.1])).mp hk.1
  have hku := (lt_sub_iff_add_lt.mp hk.2)
  change k+a/(2*u)<1 at hku
  have hku' := (div_lt_iff₀ (show 0<2*u by linarith)).mp (show a/(2*u)<1-k by linarith)
  have hn0 : 0<2*(1-k) := by linarith
  have hnb : b<shootingN a k := by
    unfold shootingN
    apply (lt_div_iff₀ hn0).mpr
    nlinarith
  have hnu : shootingN a k<u := by unfold shootingN; apply (div_lt_iff₀ hn0).mpr; nlinarith
  have hN : (1-k)*shootingN a k=a/2 := by unfold shootingN; field_simp [show 1-k≠0 by linarith]
  have hp0 : 0<nullcline b k u := by
    unfold nullcline
    have hh := mul_lt_mul_of_pos_left hu.1 hkP
    exact div_pos (by nlinarith) (sub_pos.mpr hu.1)
  have hp1 : nullcline b k u<1 := by
    unfold nullcline
    apply (div_lt_one (sub_pos.mpr hu.1)).mpr
    nlinarith
  exact ⟨hkP,hk1,by nlinarith,hnb,hnu,hN,hp0,hp1⟩

theorem upper_repelling_path_classification (x m : ℝ→ℝ) (s a b H c k η u : ℝ)
    (ha : 0<a) (hb : 0<b ∧ b<1) (hu : b<u ∧ u<1) (hab : 2*b=1+a)
    (hη : 0<η) (hf : activeF b H c u=0)
    (hk : shootingK0 b<k ∧ k<shootingDl a u)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    (∃ t≥s,m t≤b) ∨ (x s=nullcline b k u ∧ m s=u) ∨
      (Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN a k))) := by
  by_cases he : ∃ t≥s,m t≤b
  · exact Or.inl he
  · push Not at he
    by_cases hzero : x s=nullcline b k u ∧ m s=u
    · exact Or.inr (Or.inl hzero)
    · obtain ⟨hk0,hk1,hd,hnb,hnu,hN,hp0,hp1⟩:=upper_repelling_geometry a b u k ha hb hu hab hk
      exact Or.inr (Or.inr (upper_repelling_no_exit_limit x m s a b H c k η u (shootingN a k)
        hb hu ⟨hnb,hnu⟩ hη ⟨hk0,hk1⟩ hd hf hab hN ⟨hp0,hp1⟩ hstate hxd hmd he (not_and_or.mp hzero)))

end
end ViramelisIV
#print axioms ViramelisIV.upper_repelling_geometry
#print axioms ViramelisIV.upper_repelling_path_classification
