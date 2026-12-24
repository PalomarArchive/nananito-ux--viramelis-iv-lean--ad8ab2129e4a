module
public import ShootingTurnBracket

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_near_critical_bracket (Z : ℝ→ℝ→ℝ×ℝ) (A N a b l H c η T U V : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A) (hAN : A≤N) (hNb : N<b) (hη : 0<η)
    (ha : 0<a ∧ a<b) (hU : 0<U) (_hUT : U<T) (hV : U<V)
    (hZ : ∀ k,Z k 0=(shootingF b k a,a) ∧
      ∀ t,HasDerivAt (Z k) (clippedShootingField A N b H c k η (Z k t)) t)
    (hinside : ∀ t≥0,(Z (shootingK0 b) t).2∈Ioo A N)
    (hml : ∀ t∈Icc U V,(Z (shootingK0 b) t).2<l)
    (hleft : shootingK0 b-(Z (shootingK0 b) U).1<0)
    (hright : 0<shootingK0 b-(Z (shootingK0 b) V).1) :
    ∃ ε>0, ∀ k, |k-shootingK0 b|<ε →
      (∀ t∈Icc 0 V,(Z k t).2∈Ioo A N) ∧
      (∀ t∈Icc U V,(Z k t).2<l) ∧
      shootingF b k (Z k U).2-(Z k U).1<0 ∧
      0<shootingF b k (Z k V).2-(Z k V).1 := by
  let j:=shootingK0 b
  let m:=fun t=>(Z j t).2
  have hc : Continuous m := continuous_snd.comp (continuous_iff_continuousAt.mpr fun t=>((hZ j).2 t).continuousAt)
  have hV0 : 0<V := lt_trans hU hV
  obtain ⟨C,hC,hCB⟩ := clipped_shooting_parameter_bound Z A N b H c η a j V hb hA hAN hNb hη ha.1 ha.2 hV0.le hZ
  obtain ⟨u,hu,huMin⟩ := isCompact_Icc.exists_isMinOn (show (Icc (0:ℝ) V).Nonempty from ⟨0,⟨le_rfl,hV0.le⟩⟩) hc.continuousOn
  obtain ⟨v,hv,hvMax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) V).Nonempty from ⟨0,⟨le_rfl,hV0.le⟩⟩) hc.continuousOn
  obtain ⟨w,hw,hwMax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc U V).Nonempty from ⟨U,⟨le_rfl,hV.le⟩⟩) hc.continuousOn
  let d:=min (m u-A) (min (N-m v) (min (l-m w) (min ((Z j U).1-j) (j-(Z j V).1))))
  have hd : 0<d := lt_min (sub_pos.mpr (hinside u hu.1).1)
    (lt_min (sub_pos.mpr (hinside v hv.1).2) (lt_min (sub_pos.mpr (hml w hw))
      (lt_min (by change 0<(Z j U).1-j; linarith [hleft]) (by exact hright))))
  let D:=N/(b-N)
  have hD : 0≤D := div_nonneg (le_trans hA.le hAN) (sub_nonneg.mpr hNb.le)
  let ε:=d/(2*(C+D+1))
  have hε : 0<ε := div_pos hd (by linarith)
  refine ⟨ε,hε,?_⟩
  intro k hk
  have hk' : (C+D+1)*|k-j|<d/2 := by
    have hh := (lt_div_iff₀ (show 0<2*(C+D+1) by linarith)).mp hk
    nlinarith
  have hsmall : C*|k-j|<d/2 := by nlinarith [mul_nonneg hD (abs_nonneg (k-j)),abs_nonneg (k-j)]
  have hclose : ∀ t∈Icc 0 V,|(Z k t).1-(Z j t).1|<d/2 ∧ |(Z k t).2-m t|<d/2 := by
    intro t ht
    have hh := lt_of_le_of_lt (hCB k t ht) hsmall
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at hh
    exact hh
  have d1 : d≤m u-A := min_le_left _ _
  have d2 : d≤N-m v := le_trans (min_le_right _ _) (min_le_left _ _)
  have d3 : d≤l-m w := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have d4 : d≤(Z j U).1-j := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have d5 : d≤j-(Z j V).1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hstay : ∀ t∈Icc 0 V,(Z k t).2∈Ioo A N := by
    intro t ht
    have hh := abs_lt.mp (hclose t ht).2
    have hmin : m u≤m t := huMin ht
    have hmax : m t≤m v := hvMax ht
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hstay2 : ∀ t∈Icc U V,(Z k t).2<l := by
    intro t ht
    have hh := abs_lt.mp (hclose t ⟨le_trans hU.le ht.1,ht.2⟩).2
    have hmax : m t≤m w := hwMax ht
    linarith [hh.2]
  have hshift : ∀ t∈Icc 0 V, |shootingF b k (Z k t).2-j|≤D*|k-j| := by
    intro t ht
    let r:=(Z k t).2
    have hr := hstay t ht
    have hr' : 0<r ∧ r<b := ⟨lt_trans hA hr.1,lt_trans hr.2 hNb⟩
    have hp : 0≤shootingH b r := div_nonneg hr'.1.le (sub_nonneg.mpr hr'.2.le)
    have hbound : shootingH b r≤D := by
      unfold D shootingH
      apply (div_le_div_iff₀ (sub_pos.mpr hr'.2) (sub_pos.mpr hNb)).mpr
      nlinarith [mul_nonneg hb.1.le (sub_nonneg.mpr hr.2.le)]
    have he : shootingF b k r-j=(j-k)*shootingH b r := by unfold shootingF j shootingK0; ring
    change |shootingF b k r-j|≤D*|k-j|
    rw [he,abs_mul,abs_of_nonneg hp,abs_sub_comm j k,mul_comm (|k-j|)]
    exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
  refine ⟨hstay,hstay2,?_,?_⟩
  · have hh := abs_lt.mp (hclose U ⟨hU.le,hV.le⟩).1
    have hh' := abs_le.mp (hshift U ⟨hU.le,hV.le⟩)
    have hsum : (C+D)*|k-j|<d/2 := by nlinarith [abs_nonneg (k-j)]
    have hhx := abs_le.mp (show |(Z k U).1-(Z j U).1|≤C*|k-j| from by
      have hh := hCB k U ⟨hU.le,hV.le⟩
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hh
      exact le_trans (le_max_left _ _) hh)
    linarith [d4,hh'.2,hhx.1]
  · have hh' := abs_le.mp (hshift V ⟨hV0.le,le_rfl⟩)
    have hsum : (C+D)*|k-j|<d/2 := by nlinarith [abs_nonneg (k-j)]
    have hhx := abs_le.mp (show |(Z k V).1-(Z j V).1|≤C*|k-j| from by
      have hh := hCB k V ⟨hV0.le,le_rfl⟩
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hh
      exact le_trans (le_max_left _ _) hh)
    linarith [d5,hh'.1,hhx.2]

end
end ViramelisIV
#print axioms ViramelisIV.shooting_near_critical_bracket
