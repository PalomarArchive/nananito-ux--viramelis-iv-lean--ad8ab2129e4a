module
public import ShootingOpenOutcomes
public import ShootingUpperEscape

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem transverse_upper_contact_robust (m : ℝ→ℝ) (s t a n v : ℝ)
    (hst : s<t) (han : a<n) (hmt : m t=n)
    (hBefore : ∀ u∈Ioo s t,a<m u) (hc : Continuous m)
    (hv : 0<v) (hd : HasDerivAt m v t) :
    ∃ T>s,n<m T ∧ ∀ u∈Ioc s T,a<m u := by
  have hnear : ∀ᶠ u in 𝓝 t,a<m u := hc.continuousAt (Ioi_mem_nhds (by rw [hmt]; exact han))
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨T,hT,hpos⟩ := positive_derivative_right_of_zero (fun u=>m u-n) t (t+ε) v
    (by linarith) hv (hd.sub_const n) (by rw [hmt,sub_self])
  refine ⟨T,lt_trans hst hT.1,by linarith,?_⟩
  intro u hu
  by_cases hut : u<t
  · exact hBefore u ⟨hu.1,hut⟩
  · have hut' : t≤u := le_of_not_gt hut
    have huBall : u∈Metric.ball t ε := by
      rw [Metric.mem_ball,Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith,by linarith [hu.2,hT.2]⟩
    exact hεB huBall

theorem transverse_lower_contact_robust (m : ℝ→ℝ) (s t a n v : ℝ)
    (hst : s<t) (han : a<n) (hmt : m t=a)
    (hBefore : ∀ u∈Ico s t,m u<n) (hc : Continuous m)
    (hv : v<0) (hd : HasDerivAt m v t) :
    ∃ T>s,m T<a ∧ ∀ u∈Icc s T,m u<n := by
  have hnear : ∀ᶠ u in 𝓝 t,m u<n := hc.continuousAt (Iio_mem_nhds (by rw [hmt]; exact han))
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨T,hT,hpos⟩ := positive_derivative_right_of_zero (fun u=>a-m u) t (t+ε) (-v)
    (by linarith) (neg_pos.mpr hv) (hd.const_sub a) (by rw [hmt,sub_self])
  refine ⟨T,lt_trans hst hT.1,by linarith,?_⟩
  intro u hu
  by_cases hut : u<t
  · exact hBefore u ⟨hu.1,hut⟩
  · have hut' : t≤u := le_of_not_gt hut
    have huBall : u∈Metric.ball t ε := by
      rw [Metric.mem_ball,Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith,by linarith [hu.2,hT.2]⟩
    exact hεB huBall

theorem robust_return_escape_disjoint (M : ℝ→ℝ→ℝ) (n : ℝ→ℝ) (a : ℝ) :
    Disjoint (robustReturn M n a) (robustEscape M n a) := by
  apply Set.disjoint_left.mpr
  intro k hr he
  obtain ⟨T,hT,hR,hStayR⟩ := hr
  obtain ⟨U,hU,hE,hStayE⟩ := he
  rcases le_total U T with h|h
  · linarith [hStayR U ⟨hU.le,h⟩]
  · linarith [hStayE T ⟨hT,h⟩]

end
end ViramelisIV
#print axioms ViramelisIV.transverse_upper_contact_robust
#print axioms ViramelisIV.transverse_lower_contact_robust
#print axioms ViramelisIV.robust_return_escape_disjoint
