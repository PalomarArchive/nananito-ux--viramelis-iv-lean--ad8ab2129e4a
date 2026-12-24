module
public import ShootingIntegralBounds

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_cost_integral_exists_positive (x m E : ℝ→ℝ) (a n b k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a) (han : a≤n) (hnb : n<b) (hk : k<shootingK0 b) (hη : 0<η)
    (hstate : ∀ t≥0, (0<x t ∧ x t<1) ∧ m t∈Icc a n)
    (hcx : Continuous x) (hcm : Continuous m)
    (hFn : shootingF b k n=1) (_hFa : 0<shootingF b k a)
    (hw : ∀ t>0,0<shootingW b k x m t) (hW0 : shootingW b k x m 0=0)
    (hE0 : E 0=1) (hEpos : ∀ t≥0,0<E t)
    (hEd : ∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t) :
    ∃ Ic>0,Tendsto (fun t=>∫ u in 0..t,E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) atTop (𝓝 Ic) := by
  let f:=fun u=>E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))
  let d:=η*a*(1-n)*(b-n)
  let δ:=(shootingK0 b-k)/b
  have hd : 0<d := mul_pos (mul_pos (mul_pos hη ha) (by linarith)) (sub_pos.mpr hnb)
  have hδ : 0<δ := div_pos (sub_pos.mpr hk) hb.1
  have hE := shooting_factor_exponential_bound E m b k hb.1 hk
    (fun t ht=>⟨hEpos t ht,le_trans ha.le (hstate t ht).2.1,lt_of_le_of_lt (hstate t ht).2.2 hnb⟩) hE0 hEd
  have hD : ∀ t≥0,d≤η*M (m t)*(b-m t) := by
    intro t ht
    have hh := (hstate t ht).2
    have hM : a*(1-n)≤M (m t) := by
      unfold M
      exact mul_le_mul hh.1 (by linarith [hh.2]) (by linarith [hnb,hb.2]) (le_trans ha.le hh.1)
    have h1:=mul_le_mul_of_nonneg_left hM hη.le
    have h2:=mul_le_mul h1 (show b-n≤b-m t by linarith [hh.2]) (sub_nonneg.mpr hnb.le)
      (mul_nonneg hη.le (by unfold M; exact mul_nonneg (le_trans ha.le hh.1) (by linarith [hh.2,hnb,hb.2])))
    unfold d
    nlinarith only [h2]
  have hF := shooting_F_strictMono b k hb.1 hk
  have hW : ∀ t≥0,0≤shootingW b k x m t ∧ shootingW b k x m t≤1 := by
    intro t ht
    have hh := (hstate t ht).2
    have hm : m t∈Ioo 0 b := ⟨lt_of_lt_of_le ha hh.1,lt_of_le_of_lt hh.2 hnb⟩
    have hf1:=hF.monotoneOn hm ⟨lt_of_lt_of_le ha han,hnb⟩ hh.2
    rw [hFn] at hf1
    have hx := (hstate t ht).1
    refine ⟨?_,?_⟩
    · rcases eq_or_lt_of_le ht with he|he
      · rw [←he,hW0]
      · exact (hw t he).le
    · unfold shootingW
      linarith [hx.1]
  have hint : ∀ t≥0,IntervalIntegrable f volume 0 t := by
    intro t ht
    have hcE : ContinuousOn E (uIcc 0 t) := fun z hz=>(hEd z (by rw [uIcc_of_le ht] at hz; exact hz.1)).continuousAt.continuousWithinAt
    have hcF : ContinuousOn (fun z=>shootingF b k (m z)) (uIcc 0 t) := by
      intro z hz
      have hh := hstate z (by rw [uIcc_of_le ht] at hz; exact hz.1)
      exact ((shootingF_derivative b k (m z) (lt_of_le_of_lt hh.2.2 hnb).ne).continuousAt.comp hcm.continuousAt).continuousWithinAt
    have hcDen : Continuous (fun z=>η*M (m z)*(b-m z)) := by unfold M; fun_prop
    apply ContinuousOn.intervalIntegrable
    apply (hcE.mul (hcF.sub hcx.continuousOn)).div hcDen.continuousOn
    intro z hz
    exact (lt_of_lt_of_le hd (hD z (by rw [uIcc_of_le ht] at hz; exact hz.1))).ne'
  have hbound : ∀ t≥0,0≤f t ∧ f t≤(1/d)*Real.exp (-δ*t) := by
    intro t ht
    have hh:=hW t ht
    have hden:=hD t ht
    have hden' := lt_of_lt_of_le hd hden
    have hnum : E t*shootingW b k x m t≤E t := by nlinarith [mul_le_mul_of_nonneg_left hh.2 (hEpos t ht).le]
    have hnum' : 0≤E t*shootingW b k x m t := mul_nonneg (hEpos t ht).le hh.1
    change 0≤E t*shootingW b k x m t/(η*M (m t)*(b-m t)) ∧ _
    refine ⟨div_nonneg hnum' hden'.le,?_⟩
    have h1:=div_le_div_of_nonneg_right hnum hden'.le
    have h2: E t/(η*M (m t)*(b-m t))≤E t/d := by
      apply (div_le_div_iff₀ hden' hd).mpr
      exact mul_le_mul_of_nonneg_left hden (hEpos t ht).le
    have h3:=div_le_div_of_nonneg_right (hE t ht) hd.le
    have h3' : E t/d≤Real.exp (-δ*t)/d := by
      convert h3 using 2
      unfold δ
      ring
    exact le_trans h1 (le_trans h2 (by convert h3' using 1; ring))
  obtain ⟨Ic,_,_,hlim⟩ := exponential_dominated_improper_integral f (1/d) δ (div_nonneg zero_le_one hd.le) hδ hint hbound
  have hpos := shooting_cost_integral_positive x m E 0 b k η Ic hb hη
    (fun t ht=>⟨hEpos t ht.le,lt_of_lt_of_le ha (hstate t ht.le).2.1,lt_of_le_of_lt (hstate t ht.le).2.2 hnb,sub_pos.mp (hw t ht)⟩)
    hint hlim
  exact ⟨Ic,hpos,hlim⟩

end
end ViramelisIV
#print axioms ViramelisIV.shooting_cost_integral_exists_positive
