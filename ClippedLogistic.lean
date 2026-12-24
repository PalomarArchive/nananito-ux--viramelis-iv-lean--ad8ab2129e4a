module
public import ClampedODE
public import ShootingTrichotomy

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem clipped_logistic_interior (x v : ℝ→ℝ) (s : ℝ)
    (hx : 0<x s ∧ x s<1) (hcx : Continuous x) (hcv : Continuous v)
    (hxd : ∀ t≥s,HasDerivAt x (X (clampReal 0 1 (x t))*v t) t) :
    ∀ t≥s,0<x t ∧ x t<1 := by
  intro t ht
  by_contra hn
  have hex : x t≤0 ∨ 1≤x t := by
    by_cases h : 0<x t
    · exact Or.inr (le_of_not_gt (fun h' => hn ⟨h,h'⟩))
    · exact Or.inl (le_of_not_gt h)
  have hst : s<t := lt_of_le_of_ne ht (by intro h; rw [← h] at hex; rcases hex with h|h <;> linarith [hx.1,hx.2])
  have hnear : ∀ᶠ u in 𝓝 s,x u∈Ioo 0 1 := hcx.continuousAt (Ioo_mem_nhds hx.1 hx.2)
  obtain ⟨ε,hε,hεb⟩ := Metric.mem_nhds_iff.mp hnear
  let δ:=min (ε/2) ((t-s)/2)
  have hδ : 0<δ := lt_min (div_pos hε (by norm_num)) (div_pos (sub_pos.mpr hst) (by norm_num))
  let u:=s+δ
  have hsu : s<u := by unfold u; linarith
  have hut : u≤t := by unfold u; have hh := min_le_right (ε/2) ((t-s)/2); linarith
  have hinside : ∀ z∈Ioc s u,x z∈Ioo 0 1 := by
    intro z hz
    have hzBall : z∈Metric.ball s ε := by
      rw [Metric.mem_ball,Real.dist_eq]
      have hδle : δ≤ε/2 := min_le_left _ _
      exact abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
    exact hεb hzBall
  obtain ⟨r,hur,hr,hrBefore⟩ := shooting_first_boundary_contact x s u 0 1 hcx hsu hinside ⟨t,hut,hex⟩
  have hsr := lt_trans hsu hur
  have hxRange : ∀ z∈Icc s r,x z∈Icc 0 1 := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with h|h
    · rw [← h]; exact ⟨hx.1.le,hx.2.le⟩
    · rcases eq_or_lt_of_le hz.2 with he|he
      · rw [he]; rcases hr with hh|hh <;> rw [hh] <;> norm_num
      · exact Ioo_subset_Icc_self (hrBefore z ⟨h,he⟩)
  have hc : IsCompact (Icc s r) := isCompact_Icc
  have hcompact := hc.image hcv.abs
  obtain ⟨C,hC⟩ := hcompact.bddAbove
  let K:=max C 0
  have hK : 0≤K := le_max_right _ _
  have hvB : ∀ z∈Icc s r,|v z|≤K := fun z hz=>le_trans (hC ⟨z,hz,rfl⟩) (le_max_left _ _)
  have hdx : ∀ z∈Icc s r, HasDerivAt x (X (x z)*v z) z := by
    intro z hz
    simpa only [clampReal_eq 0 1 (x z) (hxRange z hz)] using hxd z hz.1
  have hlow : ∀ z∈Icc s r,-K*x z≤X (x z)*v z := by
    intro z hz
    have hh := hxRange z hz
    have hX : 0≤X (x z) := by unfold X; exact mul_nonneg hh.1 (sub_nonneg.mpr hh.2)
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hvB z hz)).1 hX
    have h2 := mul_nonneg hK (sq_nonneg (x z))
    unfold X at h1 ⊢
    nlinarith
  have hupp : ∀ z∈Icc s r,X (x z)*v z≤K*(1-x z) := by
    intro z hz
    have hh := hxRange z hz
    have hX : 0≤X (x z) := by unfold X; exact mul_nonneg hh.1 (sub_nonneg.mpr hh.2)
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hvB z hz)).2 hX
    have h2 := mul_nonneg hK (sq_nonneg (1-x z))
    unfold X at h1 ⊢
    nlinarith
  have hlower : Real.exp (K*s)*x s≤Real.exp (K*r)*x r := by
    have hd : ∀ z∈Icc s r,HasDerivAt (fun u=>Real.exp (K*u)*x u)
      (Real.exp (K*z)*(K*x z+X (x z)*v z)) z := by
      intro z hz
      convert (((hasDerivAt_id z).const_mul K).exp.mul (hdx z hz)) using 1
      · funext z; simp
      · simp only [id_eq]; ring
    have hh := right_deriv_lower_bound (fun u=>Real.exp (K*u)*x u)
      (fun z=>Real.exp (K*z)*(K*x z+X (x z)*v z)) s r 0 hsr.le
      (fun z hz=>(hd z hz).continuousAt.continuousWithinAt)
      (fun z hz=>(hd z (Ioo_subset_Icc_self hz)).hasDerivWithinAt)
      (fun z hz=>mul_nonneg (Real.exp_pos _).le (by linarith [hlow z (Ioo_subset_Icc_self hz)]))
    linarith
  have hupper : Real.exp (K*s)*(1-x s)≤Real.exp (K*r)*(1-x r) := by
    have hd : ∀ z∈Icc s r,HasDerivAt (fun u=>Real.exp (K*u)*(1-x u))
      (Real.exp (K*z)*(K*(1-x z)-X (x z)*v z)) z := by
      intro z hz
      convert (((hasDerivAt_id z).const_mul K).exp.mul ((hdx z hz).const_sub 1)) using 1
      · funext z; simp
      · simp only [id_eq]; ring
    have hh := right_deriv_lower_bound (fun u=>Real.exp (K*u)*(1-x u))
      (fun z=>Real.exp (K*z)*(K*(1-x z)-X (x z)*v z)) s r 0 hsr.le
      (fun z hz=>(hd z hz).continuousAt.continuousWithinAt)
      (fun z hz=>(hd z (Ioo_subset_Icc_self hz)).hasDerivWithinAt)
      (fun z hz=>mul_nonneg (Real.exp_pos _).le (by linarith [hupp z (Ioo_subset_Icc_self hz)]))
    linarith
  rcases hr with hr|hr
  · rw [hr,mul_zero] at hlower
    exact (not_le_of_gt (mul_pos (Real.exp_pos _) hx.1)) hlower
  · rw [hr,sub_self,mul_zero] at hupper
    exact (not_le_of_gt (mul_pos (Real.exp_pos _) (sub_pos.mpr hx.2))) hupper

end
end ViramelisIV
#print axioms ViramelisIV.clipped_logistic_interior
