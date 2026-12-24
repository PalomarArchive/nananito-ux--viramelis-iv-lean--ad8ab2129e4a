module
public import LowerRightComplete

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem right_deriv_eq_of_formula_on_right (f g : ℝ→ℝ) (t ε v : ℝ)
    (hε : 0<ε) (hf : Continuous f) (hg : Continuous g)
    (hder : HasDerivWithinAt f v (Ioi t) t)
    (hd : ∀ u∈Ioo t (t+ε),HasDerivWithinAt f (g u) (Ioi u) u) :
    v=g t := by
  let G:=fun u=>f t+∫ z in t..u,g z
  have he (u : ℝ) (hu : u∈Ioo t (t+ε)) : G u=f u := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1.le hf.continuousOn
      (fun z hz=>hd z ⟨hz.1,lt_trans hz.2 hu.2⟩) (hg.intervalIntegrable t u)
    unfold G
    linarith
  have hI := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hG : HasDerivWithinAt G (g t) (Ioi t) t := (hI.const_add (f t)).hasDerivWithinAt
  have heq : f =ᶠ[𝓝[>] t] G := by
    have hnear : ∀ᶠ u in 𝓝[>] t,u<t+ε := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin,hnear] with u hu huv
    exact (he u ⟨hu,huv⟩).symm
  have hf' := hG.congr_of_eventuallyEq heq (by simp [G])
  exact (hder.derivWithin (uniqueDiffWithinAt_Ioi t)).symm.trans (hf'.derivWithin (uniqueDiffWithinAt_Ioi t))

theorem right_wall_normal_nonnegative (m : ℝ→ℝ) (t a v : ℝ)
    (hmt : m t=a) (hm : ∀ u≥t,a≤m u)
    (hmd : HasDerivWithinAt m v (Ioi t) t) :
    0≤v := by
  have hlim : Tendsto (slope m t) (𝓝[>] t) (𝓝 v) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hmd
  by_contra hn
  push Not at hn
  obtain ⟨u,hu,htu⟩ := (((tendsto_order.mp hlim).2 0 hn).and self_mem_nhdsWithin).exists
  rw [slope_def_field,hmt] at hu
  have h := (div_neg_iff.mp hu)
  rcases h with h|h
  · linarith [h.2]
  · linarith [hm u htu.le,h.1]

theorem right_wall_positive_departure (x m Bval : ℝ→ℝ) (s t a b η k : ℝ)
    (ht : s≤t) (hmt : m t=a) (ha : 0<a ∧ a<1) (hη : 0<η)
    (hcx : Continuous x) (hcm : Continuous m)
    (hmd : ∀ u≥s,HasDerivWithinAt m (η*M (m u)*Bval u) (Ioi u) u)
    (hactive : ∀ u≥s,a<m u → Bval u=activeB b k (x u) (m u))
    (hpos : 0<η*M (m t)*Bval t) :
    Bval t=activeB b k (x t) (m t) := by
  have hlim : Tendsto (slope m t) (𝓝[>] t) (𝓝 (η*M (m t)*Bval t)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hmd t ht)
  have he : ∀ᶠ u in 𝓝[>] t,a<m u := by
    filter_upwards [(tendsto_order.mp hlim).1 0 hpos,self_mem_nhdsWithin] with u hu htu
    have htu' : t<u := htu
    rw [slope_def_field,hmt] at hu
    rcases div_pos_iff.mp hu with h|h
    · linarith [h.1]
    · linarith [h.2,htu']
  obtain ⟨ε,hε,hεb⟩ := Metric.mem_nhdsWithin_iff.mp he
  let g:=fun u=>activeMVel b η k (x u) (m u)
  have hc : Continuous g := by unfold g activeMVel M activeB; fun_prop
  have h := right_deriv_eq_of_formula_on_right m g t ε (η*M (m t)*Bval t) hε hcm hc (hmd t ht) (by
    intro u hu
    have huBall : u∈Metric.ball t ε ∩ Ioi t := by
      refine ⟨?_,hu.1⟩
      rw [Metric.mem_ball,Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hma : a<m u := hεb huBall
    have hus : s≤u := le_trans ht hu.1.le
    have hh := hmd u hus
    rw [hactive u hus hma] at hh
    exact hh)
  have hM : η*M (m t)≠0 := by rw [hmt]; unfold M; exact (mul_pos hη (mul_pos ha.1 (sub_pos.mpr ha.2))).ne'
  exact mul_left_cancel₀ hM h

theorem right_wall_rule_from_inclusion (x m Bval : ℝ→ℝ) (s t a b η k : ℝ)
    (ht : s≤t) (ha : 0<a ∧ a<1) (hmt : m t=a) (hη : 0<η)
    (hcx : Continuous x) (hcm : Continuous m) (hm : ∀ u≥t,a≤m u)
    (hmd : ∀ u≥s,HasDerivWithinAt m (η*M (m u)*Bval u) (Ioi u) u)
    (hactive : ∀ u≥s,a<m u → Bval u=activeB b k (x u) (m u))
    (hwall : activeB b k (x t) (m t)≤Bval t) :
    Bval t=activeB b k (x t) (m t) ∨ (Bval t=0 ∧ activeB b k (x t) (m t)≤0) := by
  have hnon := right_wall_normal_nonnegative m t a _ hmt hm (hmd t ht)
  have hM : 0<η*M (m t) := by rw [hmt]; unfold M; exact mul_pos hη (mul_pos ha.1 (sub_pos.mpr ha.2))
  rcases hnon.eq_or_lt with he|hp
  · have hb : Bval t=0 := (mul_eq_zero.mp he.symm).resolve_left hM.ne'
    exact Or.inr ⟨hb,by linarith⟩
  · exact Or.inl (right_wall_positive_departure x m Bval s t a b η k ht hmt ha hη hcx hcm hmd hactive hp)

theorem lower_full_right_inclusion (x m Bval : ℝ→ℝ) (s q η k c : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc0 : 0<c) (hH : c<height q)
    (hη : 0<η) (hk : 1/(2*center q)<k)
    (hcx : Continuous x) (hcm : Continuous m) (hs : m s<center q)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (X (x t)*fullF (leftThreshold q) c (m t)) t)
    (hmd : ∀ t≥s,HasDerivWithinAt m (η*M (m t)*Bval t) (Ioi t) t)
    (hbelow : ∀ t≥s,m t<leftThreshold q → Bval t=inactiveB k (m t))
    (habove : ∀ t≥s,leftThreshold q<m t → Bval t=activeB (center q) k (x t) (m t))
    (hwall : ∀ t≥s,m t=leftThreshold q →
      activeB (center q) k (x t) (m t)≤Bval t ∧ Bval t≤ inactiveB k (m t)) :
    (k<1/(2*rootL q c) → Tendsto x atTop (𝓝 (nullcline (center q) k (rootL q c))) ∧ Tendsto m atTop (𝓝 (rootL q c))) ∧
    (1/(2*rootL q c)≤k → Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k)))) := by
  apply lower_full_right_trajectory x m Bval s q η k c hq hq1 hc0 hH hη hk hcx hcm hs hstate hxd hmd hbelow habove hwall
  intro hkA t ht hmt
  let a:=leftThreshold q
  have ha : 0<a ∧ a<1 := by unfold a leftThreshold; constructor <;> linarith
  have hk0 : 0<k := lt_trans (div_pos (by norm_num) (by unfold center; linarith)) hk
  have hB : 0<1/2-k*a := by
    have hh := (lt_div_iff₀ (show 0<2*a by linarith [ha.1])).mp hkA
    nlinarith
  have hStay : ∀ u≥t,a≤m u := by
    apply right_no_reentry_below m (fun u=>η*M (m u)*Bval u) t a hcm hmt.ge
      (fun u hu=>hmd u (le_trans ht hu))
    intro u hu hma
    have hus := le_trans ht hu
    have hm := (hstate u hus).2
    have hBd : 0≤ inactiveB k (m u) := by
      unfold inactiveB
      nlinarith [mul_nonneg hk0.le (sub_nonneg.mpr hma.le)]
    rw [hbelow u hus hma]
    unfold M
    exact mul_nonneg (mul_nonneg hη.le (mul_nonneg hm.1.le (sub_nonneg.mpr hm.2.le))) hBd
  exact right_wall_rule_from_inclusion x m Bval s t a (center q) η k ht ha hmt hη hcx hcm hStay hmd habove (hwall t ht hmt).1

end
end ViramelisIV
#print axioms ViramelisIV.right_deriv_eq_of_formula_on_right
#print axioms ViramelisIV.right_wall_normal_nonnegative
#print axioms ViramelisIV.right_wall_positive_departure
#print axioms ViramelisIV.right_wall_rule_from_inclusion
#print axioms ViramelisIV.lower_full_right_inclusion
