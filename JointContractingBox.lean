module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JointSaddleSmoothField

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

def jointParameterBox (p0 : ShootingFullParams) (ρ ε a b : ℝ) : Set (ShootingFullParams×ℝ×ℝ) :=
  Metric.closedBall p0 ρ ×ˢ (Icc 0 ε ×ˢ Icc a b)

def jointPartialY (F : ShootingFullParams×ℝ×ℝ→ℝ) (p : ShootingFullParams) (u y : ℝ) : ℝ :=
  (fderiv ℝ F (p,u,y)) (0,0,1)

theorem joint_height_derivative (F : ShootingFullParams×ℝ×ℝ→ℝ) (p : ShootingFullParams) (u y : ℝ)
    (hF : ContDiffAt ℝ 1 F (p,u,y)) :
    HasDerivAt (fun z=>F (p,u,z)) (jointPartialY F p u y) y := by
  have hh : HasDerivAt (fun z:ℝ=>(p,u,z)) ((0:ShootingFullParams),(0:ℝ),(1:ℝ)) y :=
    (hasDerivAt_const y p).prodMk ((hasDerivAt_const y u).prodMk (hasDerivAt_id y))
  exact (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y hh

theorem joint_height_partial_continuousAt (F : ShootingFullParams×ℝ×ℝ→ℝ) (p : ShootingFullParams) (u y : ℝ)
    (hF : ContDiffAt ℝ 1 F (p,u,y)) :
    ContinuousAt (fun z:ShootingFullParams×ℝ×ℝ=>jointPartialY F z.1 z.2.1 z.2.2) (p,u,y) := by
  have hh := hF.continuousAt_fderiv (by norm_num)
  exact hh.clm_apply continuousAt_const

theorem joint_box_contraction (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (ρ ε a b β : ℝ)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 F z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY F z.1 z.2.1 z.2.2≤ -β) :
    ∀ p∈Metric.closedBall p0 ρ,∀ u∈Icc 0 ε,∀ y∈Icc a b,∀ z∈Icc a b,
      (y-z)*(F (p,u,y)-F (p,u,z))≤ -β*(y-z)^2 := by
  intro p hp u hu y hy z hz
  let G:=fun v=>F (p,u,v)+β*v
  have hG : ∀ v∈Icc a b,HasDerivAt G (jointPartialY F p u v+β) v := by
    intro v hv
    have hh := joint_height_derivative F p u v (hCD (p,u,v) ⟨hp,hu,hv⟩)
    convert hh.add ((hasDerivAt_id v).const_mul β) using 1
    · rfl
    · rw [mul_one]
  have hanti : AntitoneOn G (Icc a b) := by
    intro v hv w hw hvw
    rcases eq_or_lt_of_le hvw with he|he
    · rw [he]
    · apply derivative_nonpositive_endpoint G (fun q=>jointPartialY F p u q+β) v w he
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

theorem joint_common_contracting_box (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (y0 α d : ℝ)
    (hy0 : 0<y0) (hα : 0<α) (hd : 0<d)
    (hCD : ∀ z∈Metric.ball (p0,0,y0) d,ContDiffAt ℝ 1 F z)
    (hF0 : ∀ y,|y-y0|<d → F (p0,0,y)= -α*(y-y0))
    (hD0 : jointPartialY F p0 0 y0= -α) :
    ∃ ρ ε r,0<ρ ∧ 0<ε ∧ ε<1 ∧ 0<r ∧ r<y0 ∧
      jointParameterBox p0 ρ ε (y0-r) (y0+r)⊆Metric.ball (p0,0,y0) d ∧
      (∀ z∈jointParameterBox p0 ρ ε (y0-r) (y0+r),jointPartialY F z.1 z.2.1 z.2.2≤ -(α/2)) ∧
      (∀ p∈Metric.closedBall p0 ρ,∀ u∈Icc 0 ε,0<F (p,u,y0-r) ∧ F (p,u,y0+r)<0) ∧
      ∀ p∈Metric.closedBall p0 ρ,∀ u∈Icc 0 ε,∀ y∈Icc (y0-r) (y0+r),∀ z∈Icc (y0-r) (y0+r),
        (y-z)*(F (p,u,y)-F (p,u,z))≤ -(α/2)*(y-z)^2 := by
  have hC0 := hCD (p0,0,y0) (Metric.mem_ball_self hd)
  have hcD := joint_height_partial_continuousAt F p0 0 y0 hC0
  have hn : ∀ᶠ z : ShootingFullParams×ℝ×ℝ in 𝓝 (p0,0,y0),jointPartialY F z.1 z.2.1 z.2.2< -(α/2) :=
    hcD (Iio_mem_nhds (show jointPartialY F p0 0 y0< -(α/2) by rw [hD0]; linarith))
  obtain ⟨D,hD,hDb⟩ := Metric.mem_nhds_iff.mp hn
  let r:=min (y0/2) (min (d/2) (D/2))
  have hr : 0<r := lt_min (div_pos hy0 (by norm_num)) (lt_min (div_pos hd (by norm_num)) (div_pos hD (by norm_num)))
  have hry : r<y0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrd : r≤d/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrD : r≤D/2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hr0 : r<d := by linarith
  have hL : 0<F (p0,0,y0-r) := by rw [hF0 _ (by rw [show y0-r-y0= -r by ring,abs_neg,abs_of_pos hr]; exact hr0)]; nlinarith
  have hU : F (p0,0,y0+r)<0 := by rw [hF0 _ (by rw [show y0+r-y0=r by ring,abs_of_pos hr]; exact hr0)]; nlinarith
  have hLball : (p0,0,y0-r)∈Metric.ball ((p0,0,y0):ShootingFullParams×ℝ×ℝ) d := by
    change max (dist p0 p0) (max (dist (0:ℝ) 0) (dist (y0-r) y0))<d
    rw [dist_self,dist_self,Real.dist_eq,show y0-r-y0= -r by ring,abs_neg,abs_of_pos hr]
    simpa [max_eq_right hr.le] using hr0
  have hUball : (p0,0,y0+r)∈Metric.ball ((p0,0,y0):ShootingFullParams×ℝ×ℝ) d := by
    change max (dist p0 p0) (max (dist (0:ℝ) 0) (dist (y0+r) y0))<d
    rw [dist_self,dist_self,Real.dist_eq,show y0+r-y0=r by ring,abs_of_pos hr]
    simpa [max_eq_right hr.le] using hr0
  obtain ⟨dl,hdl,hl⟩ := Metric.mem_nhds_iff.mp (show ∀ᶠ z in 𝓝 (p0,0,y0-r),0<F z from (hCD _ hLball).continuousAt (Ioi_mem_nhds hL))
  obtain ⟨du,hdu,hu⟩ := Metric.mem_nhds_iff.mp (show ∀ᶠ z in 𝓝 (p0,0,y0+r), F z<0 from (hCD _ hUball).continuousAt (Iio_mem_nhds hU))
  let ρ:=min (1/2) (min (d/2) (min (D/2) (min (dl/2) (du/2))))
  have hρ : 0<ρ := lt_min (by norm_num) (lt_min (div_pos hd (by norm_num)) (lt_min (div_pos hD (by norm_num)) (lt_min (div_pos hdl (by norm_num)) (div_pos hdu (by norm_num)))))
  have hρ1 : ρ<1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hρd : ρ≤d/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρD : ρ≤D/2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hρl : ρ≤dl/2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hρu : ρ≤du/2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hdist (z : ShootingFullParams×ℝ×ℝ) (hz : z∈jointParameterBox p0 ρ ρ (y0-r) (y0+r)) :
      dist z (p0,0,y0)≤max ρ r := by
    change max (dist z.1 p0) (max (dist z.2.1 0) (dist z.2.2 y0))≤max ρ r
    rw [Real.dist_eq,Real.dist_eq,sub_zero]
    apply max_le
    · exact le_trans (Metric.mem_closedBall.mp hz.1) (le_max_left _ _)
    · apply max_le
      · rw [abs_of_nonneg hz.2.1.1]
        exact le_trans hz.2.1.2 (le_max_left _ _)
      · exact le_trans (abs_le.mpr ⟨by linarith [hz.2.2.1],by linarith [hz.2.2.2]⟩) (le_max_right _ _)
  have hsub : jointParameterBox p0 ρ ρ (y0-r) (y0+r)⊆Metric.ball (p0,0,y0) d := by
    intro z hz
    exact lt_of_le_of_lt (hdist z hz) (max_lt (by linarith) (by linarith))
  have hDb' : ∀ z∈jointParameterBox p0 ρ ρ (y0-r) (y0+r),jointPartialY F z.1 z.2.1 z.2.2≤ -(α/2) :=
    fun z hz=>(hDb (lt_of_le_of_lt (hdist z hz) (max_lt (by linarith) (by linarith)))).le
  refine ⟨ρ,ρ,r,hρ,hρ,hρ1,hr,hry,hsub,hDb',?_,joint_box_contraction F p0 ρ ρ (y0-r) (y0+r) (α/2) (fun z hz=>hCD z (hsub hz)) hDb'⟩
  intro p hp u hu'
  have hb (z : ℝ) : dist (p,u,z) (p0,0,z)≤ρ := by
    change max (dist p p0) (max (dist u 0) (dist z z))≤ρ
    rw [Real.dist_eq,sub_zero,dist_self]
    rw [max_eq_left (abs_nonneg u)]
    exact max_le (Metric.mem_closedBall.mp hp) (by rw [abs_of_nonneg hu'.1]; exact hu'.2)
  exact ⟨hl (lt_of_le_of_lt (hb _) (by linarith)),hu (lt_of_le_of_lt (hb _) (by linarith))⟩

end
end ViramelisIV
#print axioms ViramelisIV.joint_height_derivative
#print axioms ViramelisIV.joint_height_partial_continuousAt
#print axioms ViramelisIV.joint_box_contraction
#print axioms ViramelisIV.joint_common_contracting_box
