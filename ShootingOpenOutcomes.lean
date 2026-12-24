module
public import ShootingParameterDependence

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

def robustReturn (M : ℝ→ℝ→ℝ) (n : ℝ→ℝ) (a : ℝ) : Set ℝ :=
  {k | ∃ T>0,M k T<a ∧ ∀ t∈Icc 0 T,M k t<n k}

def robustEscape (M : ℝ→ℝ→ℝ) (n : ℝ→ℝ) (a : ℝ) : Set ℝ :=
  {k | ∃ T>0,n k<M k T ∧ ∀ t∈Ioc 0 T,a<M k t}

theorem robust_return_open (M : ℝ→ℝ→ℝ) (n : ℝ→ℝ) (a : ℝ)
    (hc : ∀ k,Continuous (M k)) (hn : Continuous n)
    (hdep : ∀ k T, 0<T → ∃ C≥0,∀ j t,t∈Icc 0 T → |M j t-M k t|≤C*|j-k|) :
    IsOpen (robustReturn M n a) := by
  apply Metric.isOpen_iff.mpr
  intro k hk
  obtain ⟨T,hT,hReturn,hStay⟩ := hk
  obtain ⟨C,hC,hCB⟩ := hdep k T hT
  obtain ⟨u,hu,huMax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) T).Nonempty from ⟨0,⟨le_rfl,hT.le⟩⟩) (hc k).continuousOn
  let d:=min (a-M k T) (n k-M k u)
  have hd : 0<d := lt_min (sub_pos.mpr hReturn) (sub_pos.mpr (hStay u hu))
  have hN : ∀ᶠ j in 𝓝 k,|n j-n k|<d/4 := by
    have hN0 : Tendsto n (𝓝 k) (𝓝 (n k)) := hn.continuousAt.tendsto
    have hh := Metric.tendsto_nhds.mp hN0 (d/4) (by positivity)
    simpa only [Real.dist_eq] using hh
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp hN
  let ρ:=min ε (d/(4*(C+1)))
  have hρ : 0<ρ := lt_min hε (div_pos hd (by linarith))
  refine ⟨ρ,hρ,?_⟩
  intro j hj
  have hj' : |j-k|<ρ := by simpa only [Metric.mem_ball,Real.dist_eq] using hj
  have hjN : |n j-n k|<d/4 := hεB (by
    rw [Metric.mem_ball,Real.dist_eq]
    exact lt_of_lt_of_le hj' (min_le_left _ _))
  have hjC : C*|j-k|<d/4 := by
    have h1 := (lt_div_iff₀ (show 0<4*(C+1) by linarith)).mp (lt_of_lt_of_le hj' (min_le_right _ _))
    nlinarith [abs_nonneg (j-k)]
  refine ⟨T,hT,?_,?_⟩
  · have hh := abs_le.mp (hCB j T ⟨hT.le,le_rfl⟩)
    have hD : d≤a-M k T := min_le_left _ _
    linarith [hh.2]
  · intro t ht
    have hh := abs_le.mp (hCB j t ht)
    have hD : d≤n k-M k u := min_le_right _ _
    have hv : M k t≤M k u := huMax ht
    have hN := abs_lt.mp hjN
    linarith [hh.2,hN.1]

theorem robust_escape_open_of_uniform_departure (M : ℝ→ℝ→ℝ) (n : ℝ→ℝ) (a : ℝ)
    (hc : ∀ k,Continuous (M k)) (hn : Continuous n)
    (hdep : ∀ k T, 0<T → ∃ C≥0,∀ j t,t∈Icc 0 T → |M j t-M k t|≤C*|j-k|)
    (hdepart : ∀ k T,0<T → ∃ d∈Ioo 0 T,∃ ε>0,∀ j,|j-k|<ε → ∀ t∈Ioc 0 d,a<M j t) :
    IsOpen (robustEscape M n a) := by
  apply Metric.isOpen_iff.mpr
  intro k hk
  obtain ⟨T,hT,hEscape,hStay⟩ := hk
  obtain ⟨D,hD,ε0,hε0,hstart⟩ := hdepart k T hT
  obtain ⟨C,hC,hCB⟩ := hdep k T hT
  obtain ⟨u,hu,huMin⟩ := isCompact_Icc.exists_isMinOn (show (Icc D T).Nonempty from ⟨D,⟨le_rfl,hD.2.le⟩⟩) (hc k).continuousOn
  let d:=min (M k T-n k) (M k u-a)
  have hd : 0<d := lt_min (sub_pos.mpr hEscape) (sub_pos.mpr (hStay u ⟨lt_of_lt_of_le hD.1 hu.1,hu.2⟩))
  have hN : ∀ᶠ j in 𝓝 k,|n j-n k|<d/4 := by
    have hN0 : Tendsto n (𝓝 k) (𝓝 (n k)) := hn.continuousAt.tendsto
    have hh := Metric.tendsto_nhds.mp hN0 (d/4) (by positivity)
    simpa only [Real.dist_eq] using hh
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp hN
  let ρ:=min ε0 (min ε (d/(4*(C+1))))
  have hρ : 0<ρ := lt_min hε0 (lt_min hε (div_pos hd (by linarith)))
  refine ⟨ρ,hρ,?_⟩
  intro j hj
  have hj' : |j-k|<ρ := by simpa only [Metric.mem_ball,Real.dist_eq] using hj
  have hjN : |n j-n k|<d/4 := hεB (by
    rw [Metric.mem_ball,Real.dist_eq]
    exact lt_of_lt_of_le hj' (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hjC : C*|j-k|<d/4 := by
    have h1 := (lt_div_iff₀ (show 0<4*(C+1) by linarith)).mp (lt_of_lt_of_le hj' (le_trans (min_le_right _ _) (min_le_right _ _)))
    nlinarith [abs_nonneg (j-k)]
  refine ⟨T,hT,?_,?_⟩
  · have hh := abs_le.mp (hCB j T ⟨hT.le,le_rfl⟩)
    have hD' : d≤M k T-n k := min_le_left _ _
    linarith [hh.1,(abs_lt.mp hjN).2]
  · intro t ht
    by_cases h : t≤D
    · exact hstart j (lt_of_lt_of_le hj' (min_le_left _ _)) t ⟨ht.1,h⟩
    · have hD' : d≤M k u-a := min_le_right _ _
      have hh := abs_le.mp (hCB j t ⟨ht.1.le,ht.2⟩)
      have hv : M k u≤M k t := huMin ⟨(le_of_not_ge h),ht.2⟩
      linarith [hh.1]

theorem shooting_transition_exists_from_open (escape ret connection : Set ℝ) (Dl k0 : ℝ)
    (he : IsOpen escape) (hr : IsOpen ret) (hdisj : Disjoint escape ret)
    (he0 : (Ioo Dl k0 ∩ escape).Nonempty) (hr0 : (Ioo Dl k0 ∩ ret).Nonempty)
    (htri : Ioo Dl k0 ⊆ escape ∪ ret ∪ connection) :
    (Ioo Dl k0 ∩ connection).Nonempty := by
  by_contra hn
  have hsub : Ioo Dl k0 ⊆ escape ∪ ret := by
    intro k hk
    rcases htri hk with h|h
    · exact h
    · exact False.elim (hn ⟨k,⟨hk,h⟩⟩)
  rcases isPreconnected_Ioo.subset_or_subset he hr hdisj hsub with h|h
  · obtain ⟨k,hk,hkr⟩ := hr0
    exact (Set.disjoint_left.mp hdisj (h hk) hkr)
  · obtain ⟨k,hk,hke⟩ := he0
    exact (Set.disjoint_left.mp hdisj hke (h hk))

end
end ViramelisIV
#print axioms ViramelisIV.robust_return_open
#print axioms ViramelisIV.robust_escape_open_of_uniform_departure
#print axioms ViramelisIV.shooting_transition_exists_from_open
