module
public import ShootingUniformDeparture
public import ShootingFamilyTrichotomy

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem clipped_connection_nearby_inside_until (Z : ℝ→ℝ→ℝ×ℝ) (A N a b l H c η k S : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A ∧ A<a) (ha : 0<a ∧ a<l)
    (hl : l<shootingN a k ∧ shootingN a k<N ∧ N<b)
    (hη : 0<η) (hf : activeF b H c l=0) (hk : k<1) (hS : 0<S)
    (hFa : 0<shootingF b k a ∧ shootingF b k a<1)
    (hZ : ∀ j,Z j 0=(shootingF b j a,a) ∧
        ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t)
    (hbase : ∀ t>0,(Z k t).2∈Ioo a (shootingN a k)) :
    ∃ δ>0,∀ j,|j-k|<δ → ∀ t∈Ioc 0 S,(Z j t).2∈Ioo a (shootingN a j) := by
  have haN : a<N := lt_trans (lt_trans ha.2 hl.1) hl.2.1
  obtain ⟨d,hd,δ0,hδ0,hdep0⟩ := clipped_shooting_uniform_departure Z A N a b l H c η k S hb hA.1 hA.2 ha haN hl.2.2
    (lt_trans hl.1 (lt_trans hl.2.1 hl.2.2)) hη hS hf hFa hZ
  obtain ⟨C,hC,hdep⟩ := clipped_shooting_parameter_bound Z A N b H c η a k S hb hA.1 (le_trans hA.2.le haN.le) hl.2.2 hη ha.1 (lt_trans haN hl.2.2) hS.le hZ
  have hc : Continuous (fun t=>(Z k t).2) := continuous_snd.comp (continuous_iff_continuousAt.mpr fun t=>((hZ k).2 t).continuousAt)
  obtain ⟨u,hu,huMin⟩ := isCompact_Icc.exists_isMinOn (show (Icc d S).Nonempty from ⟨d,le_rfl,hd.2.le⟩) hc.continuousOn
  obtain ⟨v,hv,hvMax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) S).Nonempty from ⟨0,le_rfl,hS.le⟩) hc.continuousOn
  have hvb : (Z k v).2<shootingN a k := by
    rcases eq_or_lt_of_le hv.1 with h|h
    · rw [←h,(hZ k).1]
      exact lt_trans ha.2 hl.1
    · exact (hbase v h).2
  let e:=min ((Z k u).2-a) (shootingN a k-(Z k v).2)
  have he : 0<e := lt_min (sub_pos.mpr (hbase u (lt_of_lt_of_le hd.1 hu.1)).1) (sub_pos.mpr hvb)
  have hnC : ContinuousAt (shootingN a) k := (shootingN_continuous_below_one a k hk).continuousAt (Iio_mem_nhds hk)
  have he1 : ∀ᶠ j in 𝓝 k,|shootingN a j-shootingN a k|<e/3 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hnC.tendsto (e/3) (by positivity)
  obtain ⟨r,hr,hrB⟩ := Metric.eventually_nhds_iff.mp he1
  let δ:=min δ0 (min r (e/(3*(C+1))))
  have hδ : 0<δ := lt_min hδ0 (lt_min hr (div_pos he (by linarith)))
  refine ⟨δ,hδ,?_⟩
  intro j hj t ht
  have hj0 : |j-k|<δ0 := lt_of_lt_of_le hj (min_le_left _ _)
  have hjN : |shootingN a j-shootingN a k|<e/3 :=
    hrB (by rw [Real.dist_eq]; exact lt_of_lt_of_le hj (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hjC : C*|j-k|<e/3 := by
    have hh := (lt_div_iff₀ (show 0<3*(C+1) by linarith)).mp (lt_of_lt_of_le hj (le_trans (min_le_right _ _) (min_le_right _ _)))
    nlinarith [abs_nonneg (j-k)]
  have hh := hdep j t ⟨ht.1.le,ht.2⟩
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at hh
  have hm := abs_le.mp hh.2
  constructor
  · by_cases h : t≤d
    · exact hdep0 j hj0 t ⟨ht.1,h⟩
    · have hmin := huMin ⟨(lt_of_not_ge h).le,ht.2⟩
      change (Z k u).2≤(Z k t).2 at hmin
      have hh : e≤(Z k u).2-a := min_le_left _ _
      linarith [hm.1]
  · have hmax := hvMax ⟨ht.1.le,ht.2⟩
    change (Z k t).2≤(Z k v).2 at hmax
    have hh : e≤shootingN a k-(Z k v).2 := min_le_right _ _
    linarith [hm.2,(abs_lt.mp hjN).1]

end
end ViramelisIV
#print axioms ViramelisIV.clipped_connection_nearby_inside_until
