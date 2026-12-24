module
public import TriplePartials

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

def regularParameterBox (ρ ε a b : ℝ) : Set (ℝ×ℝ×ℝ) :=
  Icc (-ρ) ρ ×ˢ (Icc 0 ε ×ˢ Icc a b)

theorem triple_box_contraction (F : ℝ×ℝ×ℝ→ℝ) (ρ ε a b β : ℝ)
    (hCD : ∀ z∈regularParameterBox ρ ε a b,ContDiffAt ℝ 1 F z)
    (hD : ∀ z∈regularParameterBox ρ ε a b,partialY F z.1 z.2.1 z.2.2≤ -β) :
    ∀ p∈Icc (-ρ) ρ,∀ u∈Icc 0 ε,∀ y∈Icc a b,∀ z∈Icc a b,
      (y-z)*(F (p,u,y)-F (p,u,z))≤ -β*(y-z)^2 := by
  intro p hp u hu y hy z hz
  let G:=fun v=>F (p,u,v)+β*v
  have hG : ∀ v∈Icc a b,HasDerivAt G (partialY F p u v+β) v := by
    intro v hv
    have hh := triple_height_derivative F p u v (hCD (p,u,v) ⟨hp,hu,hv⟩)
    convert hh.add ((hasDerivAt_id v).const_mul β) using 1
    · rfl
    · rw [mul_one]
  have hanti : AntitoneOn G (Icc a b) := by
    intro v hv w hw hvw
    rcases eq_or_lt_of_le hvw with he|he
    · rw [he]
    · apply derivative_nonpositive_endpoint G (fun q=>partialY F p u q+β) v w he
        (fun q hq=>(hG q ⟨le_trans hv.1 hq.1,le_trans hq.2 hw.2⟩).continuousAt.continuousWithinAt)
        (fun q hq=>hG q ⟨le_trans hv.1 hq.1.le,le_trans hq.2.le hw.2⟩)
      intro q hq
      linarith [hD (p,u,q) ⟨hp,hu,⟨le_trans hv.1 hq.1.le,le_trans hq.2.le hw.2⟩⟩]
  rcases le_total y z with h|h
  · have hh:=hanti hy hz h
    unfold G at hh
    nlinarith [mul_nonneg (show 0≤z-y by linarith) (show 0≤F (p,u,y)+β*y-(F (p,u,z)+β*z) by linarith)]
  · have hh:=hanti hz hy h
    unfold G at hh
    nlinarith [mul_nonneg (show 0≤y-z by linarith) (show 0≤F (p,u,z)+β*z-(F (p,u,y)+β*y) by linarith)]

theorem triple_common_contracting_box (F : ℝ×ℝ×ℝ→ℝ) (y0 α d : ℝ)
    (hy0 : 0<y0) (hα : 0<α) (hd : 0<d)
    (hCD : ∀ z∈Metric.ball (0,0,y0) d,ContDiffAt ℝ 1 F z)
    (hF0 : ∀ y,|y-y0|<d → F (0,0,y)= -α*(y-y0))
    (hD0 : partialY F 0 0 y0= -α) :
    ∃ ρ ε r,0<ρ ∧ 0<ε ∧ ε<1 ∧ 0<r ∧ r<y0 ∧
      regularParameterBox ρ ε (y0-r) (y0+r)⊆Metric.ball (0,0,y0) d ∧
      (∀ z∈regularParameterBox ρ ε (y0-r) (y0+r),partialY F z.1 z.2.1 z.2.2≤ -(α/2)) ∧
      (∀ p∈Icc (-ρ) ρ,∀ u∈Icc 0 ε,0<F (p,u,y0-r) ∧ F (p,u,y0+r)<0) ∧
      ∀ p∈Icc (-ρ) ρ,∀ u∈Icc 0 ε,∀ y∈Icc (y0-r) (y0+r),∀ z∈Icc (y0-r) (y0+r),
        (y-z)*(F (p,u,y)-F (p,u,z))≤ -(α/2)*(y-z)^2 := by
  have hC0 := hCD (0,0,y0) (Metric.mem_ball_self hd)
  have hcD := triple_height_partial_continuousAt F 0 0 y0 hC0
  have hn : ∀ᶠ z : ℝ×ℝ×ℝ in 𝓝 (0,0,y0),partialY F z.1 z.2.1 z.2.2< -(α/2) :=
    hcD (Iio_mem_nhds (show partialY F 0 0 y0< -(α/2) by rw [hD0]; linarith))
  obtain ⟨D,hD,hDb⟩ := Metric.mem_nhds_iff.mp hn
  let r:=min (y0/2) (min (d/2) (D/2))
  have hr : 0<r := lt_min (div_pos hy0 (by norm_num)) (lt_min (div_pos hd (by norm_num)) (div_pos hD (by norm_num)))
  have hry : r<y0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrd : r≤d/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrD : r≤D/2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hr0 : r<d := by linarith
  have hL : 0<F (0,0,y0-r) := by rw [hF0 _ (by rw [show y0-r-y0= -r by ring,abs_neg,abs_of_pos hr]; exact hr0)]; nlinarith
  have hU : F (0,0,y0+r)<0 := by rw [hF0 _ (by rw [show y0+r-y0=r by ring,abs_of_pos hr]; exact hr0)]; nlinarith
  have hLball : (0,0,y0-r)∈Metric.ball ((0,0,y0):ℝ×ℝ×ℝ) d := by
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,dist_self,Real.dist_eq,show y0-r-y0= -r by ring,abs_neg,abs_of_pos hr]
    simpa [max_eq_right hr.le] using hr0
  have hUball : (0,0,y0+r)∈Metric.ball ((0,0,y0):ℝ×ℝ×ℝ) d := by
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,dist_self,Real.dist_eq,show y0+r-y0=r by ring,abs_of_pos hr]
    simpa [max_eq_right hr.le] using hr0
  obtain ⟨dl,hdl,hl⟩ := Metric.mem_nhds_iff.mp (show ∀ᶠ z in 𝓝 (0,0,y0-r),0<F z from (hCD _ hLball).continuousAt (Ioi_mem_nhds hL))
  obtain ⟨du,hdu,hu⟩ := Metric.mem_nhds_iff.mp (show ∀ᶠ z in 𝓝 (0,0,y0+r), F z<0 from (hCD _ hUball).continuousAt (Iio_mem_nhds hU))
  let ρ:=min (1/2) (min (d/2) (min (D/2) (min (dl/2) (du/2))))
  have hρ : 0<ρ := lt_min (by norm_num) (lt_min (div_pos hd (by norm_num)) (lt_min (div_pos hD (by norm_num)) (lt_min (div_pos hdl (by norm_num)) (div_pos hdu (by norm_num)))))
  have hρ1 : ρ<1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hρd : ρ≤d/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρD : ρ≤D/2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hρl : ρ≤dl/2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hρu : ρ≤du/2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hdist (z : ℝ×ℝ×ℝ) (hz : z∈regularParameterBox ρ ρ (y0-r) (y0+r)) :
      dist z (0,0,y0)≤max ρ r := by
    rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
    apply max_le
    · exact le_trans (abs_le.mpr hz.1) (le_max_left _ _)
    · apply max_le
      · rw [abs_of_nonneg hz.2.1.1]
        exact le_trans hz.2.1.2 (le_max_left _ _)
      · exact le_trans (abs_le.mpr ⟨by linarith [hz.2.2.1],by linarith [hz.2.2.2]⟩) (le_max_right _ _)
  have hsub : regularParameterBox ρ ρ (y0-r) (y0+r)⊆Metric.ball (0,0,y0) d := by
    intro z hz
    exact lt_of_le_of_lt (hdist z hz) (max_lt (by linarith) (by linarith))
  have hDb' : ∀ z∈regularParameterBox ρ ρ (y0-r) (y0+r),partialY F z.1 z.2.1 z.2.2≤ -(α/2) :=
    fun z hz=>(hDb (lt_of_le_of_lt (hdist z hz) (max_lt (by linarith) (by linarith)))).le
  refine ⟨ρ,ρ,r,hρ,hρ,hρ1,hr,hry,hsub,hDb',?_,triple_box_contraction F ρ ρ (y0-r) (y0+r) (α/2) (fun z hz=>hCD z (hsub hz)) hDb'⟩
  intro p hp u hu'
  have hb (z : ℝ) : dist (p,u,z) (0,0,z)≤ρ := by
    rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,dist_self]
    rw [max_eq_left (abs_nonneg u)]
    exact max_le (abs_le.mpr hp) (by rw [abs_of_nonneg hu'.1]; exact hu'.2)
  exact ⟨hl (lt_of_le_of_lt (hb _) (by linarith)),hu (lt_of_le_of_lt (hb _) (by linarith))⟩

end
end ViramelisIV
#print axioms ViramelisIV.triple_box_contraction
#print axioms ViramelisIV.triple_common_contracting_box
