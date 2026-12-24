module
public import FilippovWallCapture

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem finite_wall_hit_uniform (m v : ℝ→ℝ) (s T a δ : ℝ)
    (hst : s<T) (_hδ : 0<δ) (hcm : Continuous m)
    (hmd : ∀ t∈Icc s T,HasDerivWithinAt m (v t) (Ioi t) t)
    (hbelow : ∀ t∈Icc s T,m t<a → δ≤v t)
    (habove : ∀ t∈Icc s T,a<m t → v t≤ -δ)
    (hstart : |m s-a|≤δ*(T-s)) :
    ∃ t∈Icc s T,m t=a := by
  by_contra hn
  have hs : m s≠a := fun he=>hn ⟨s,⟨le_rfl,hst.le⟩,he⟩
  rcases lt_or_gt_of_ne hs with hlow|hhigh
  · have hall : ∀ t∈Icc s T,m t<a := by
      intro t ht
      by_contra hneg
      push Not at hneg
      obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht.1 hcm.continuousOn (show a∈Icc (m s) (m t) from ⟨hlow.le,hneg⟩)
      exact hn ⟨u,⟨hu.1,le_trans hu.2 ht.2⟩,hu'⟩
    have hh := right_deriv_lower_bound m v s T δ hst.le hcm.continuousOn
      (fun t ht=>hmd t ⟨ht.1.le,ht.2.le⟩) (fun t ht=>hbelow t ⟨ht.1.le,ht.2.le⟩ (hall t ⟨ht.1.le,ht.2.le⟩))
    rw [abs_of_nonpos (sub_nonpos.mpr hlow.le)] at hstart
    linarith [hall T ⟨hst.le,le_rfl⟩]
  · have hall : ∀ t∈Icc s T,a<m t := by
      intro t ht
      by_contra hneg
      push Not at hneg
      obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' ht.1 hcm.continuousOn (show a∈Icc (m t) (m s) from ⟨hneg,hhigh.le⟩)
      exact hn ⟨u,⟨hu.1,le_trans hu.2 ht.2⟩,hu'⟩
    have hh := right_deriv_upper_bound m v s T (-δ) hst.le hcm.continuousOn
      (fun t ht=>hmd t ⟨ht.1.le,ht.2.le⟩) (fun t ht=>habove t ⟨ht.1.le,ht.2.le⟩ (hall t ⟨ht.1.le,ht.2.le⟩))
    rw [abs_of_nonneg (sub_nonneg.mpr hhigh.le)] at hstart
    linarith [hall T ⟨hst.le,le_rfl⟩]

theorem wall_field_strict_near (a b k η z : ℝ)
    (ha : 0<a ∧ a<1) (hη : 0<η) (hA : activeB b k z a < 0) (hI : 0 < inactiveB k a) :
    ∃ δ>0, ∃ r>0, ∀ x m : ℝ, |x-z|<r → |m-a|<r →
      η*M m*activeB b k x m≤ -δ ∧ δ≤η*M m*inactiveB k m := by
  let F:=fun p : ℝ×ℝ=>η*M p.2*activeB b k p.1 p.2
  let G:=fun p : ℝ×ℝ=>η*M p.2*inactiveB k p.2
  have hP : 0<η*M a := mul_pos hη (mul_pos ha.1 (sub_pos.mpr ha.2))
  have hF : F (z,a)<0 := mul_neg_of_pos_of_neg hP hA
  have hG : 0<G (z,a) := mul_pos hP hI
  let δ:=min (-(F (z,a))/2) (G (z,a)/2)
  have hδ : 0<δ := lt_min (by linarith) (by linarith)
  have hFd : F (z,a)< -δ := by
    have hd := min_le_left (-(F (z,a))/2) (G (z,a)/2)
    unfold δ
    linarith
  have hGd : δ<G (z,a) := by
    have hd := min_le_right (-(F (z,a))/2) (G (z,a)/2)
    unfold δ
    linarith
  have hFc : Continuous F := by unfold F M activeB; fun_prop
  have hGc : Continuous G := by unfold G M inactiveB; fun_prop
  have hFe : ∀ᶠ p in 𝓝 (z,a), F p < -δ := hFc.continuousAt.eventually_lt continuousAt_const hFd
  have hGe : ∀ᶠ p in 𝓝 (z,a), δ < G p := continuousAt_const.eventually_lt hGc.continuousAt hGd
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hFe.and hGe)
  refine ⟨δ,hδ,r,hr,?_⟩
  intro x m hx hm
  have hp : (x,m)∈Metric.ball (z,a) r := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
    exact ⟨hx,hm⟩
  exact ⟨(hball hp).1.le,(hball hp).2.le⟩

theorem wall_capture_neighborhood (a b k η z C : ℝ)
    (ha : 0<a ∧ a<1) (hη : 0<η) (hA : activeB b k z a < 0) (hI : 0 < inactiveB k a)
    (hC : 0<C) :
    ∃ r>0,∀ (x m B : ℝ→ℝ) (s : ℝ),
      Continuous m →
      (∀ t≥s,|x t-x s|≤C*(t-s)) →
      (∀ t≥s,|m t-m s|≤C*(t-s)) →
      (∀ t≥s,HasDerivWithinAt m (η*M (m t)*B t) (Ioi t) t) →
      (∀ t≥s,fullFilippovNormal a b k (x t) (m t) (B t)) →
      |x s-z|<r → |m s-a|<r →
      ∃ t≥s,m t=a ∧ activeB b k (x t) a < 0 := by
  obtain ⟨δ,hδ,R,hR,hF⟩ := wall_field_strict_near a b k η z ha hη hA hI
  let τ:=R/(4*C)
  have hτ : 0<τ := div_pos hR (by positivity)
  have hCτ : C*τ=R/4 := by unfold τ; field_simp [hC.ne']
  let r:=min (R/4) (δ*τ/2)
  have hr : 0<r := lt_min (by positivity) (by positivity)
  refine ⟨r,hr,?_⟩
  intro x m B s hcm hxbound hmbound hmd hB hx hm
  have hnear : ∀ t∈Icc s (s+τ), |x t-z|<R ∧ |m t-a|<R := by
    intro t ht
    have ht' : C*(t-s)≤R/4 := by rw [←hCτ]; exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC.le
    have hx' := lt_of_lt_of_le hx (min_le_left (R/4) (δ*τ/2))
    have hm' := lt_of_lt_of_le hm (min_le_left (R/4) (δ*τ/2))
    have hxt := abs_add_le (x t-x s) (x s-z)
    have hmt := abs_add_le (m t-m s) (m s-a)
    ring_nf at hxt hmt
    constructor
    · linarith [hxbound t ht.1]
    · linarith [hmbound t ht.1]
  have hstart : |m s-a|≤δ*((s+τ)-s) := by
    have hh := lt_of_lt_of_le hm (min_le_right (R/4) (δ*τ/2))
    have hd := mul_pos hδ hτ
    ring_nf
    linarith
  obtain ⟨t,ht,he⟩ := finite_wall_hit_uniform m (fun t=>η*M (m t)*B t) s (s+τ) a δ
    (by linarith) hδ hcm (fun t ht=>hmd t ht.1)
    (fun t ht hlt=>by rw [(hB t ht.1).1 hlt]; exact (hF (x t) (m t) (hnear t ht).1 (hnear t ht).2).2)
    (fun t ht hlt=>by rw [(hB t ht.1).2.1 hlt]; exact (hF (x t) (m t) (hnear t ht).1 (hnear t ht).2).1) hstart
  have hneg := (hF (x t) (m t) (hnear t ht).1 (hnear t ht).2).1
  rw [he] at hneg
  have hMa : 0<η*M a := mul_pos hη (mul_pos ha.1 (sub_pos.mpr ha.2))
  refine ⟨t,ht.1,he,?_⟩
  by_contra hn
  push Not at hn
  linarith [mul_nonneg hMa.le hn]

end
end ViramelisIV
#print axioms ViramelisIV.finite_wall_hit_uniform
#print axioms ViramelisIV.wall_field_strict_near
#print axioms ViramelisIV.wall_capture_neighborhood