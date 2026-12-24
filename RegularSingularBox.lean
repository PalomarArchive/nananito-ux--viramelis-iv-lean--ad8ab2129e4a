module
public import AncientSolutionExistence

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem regular_singular_contracting_box (F D : ℝ→ℝ→ℝ) (y0 α d0 : ℝ)
    (hy0 : 0<y0) (hα : 0<α) (hd0 : 0<d0)
    (hF0 : ∀ y,F 0 y= -α*(y-y0))
    (hD0 : D 0 y0= -α)
    (hFc : ∀ y,ContinuousAt (fun z:ℝ×ℝ=>F z.1 z.2) (0,y))
    (hDc : ContinuousAt (fun z:ℝ×ℝ=>D z.1 z.2) (0,y0))
    (hder : ∀ u y,|u|<d0 → |y-y0|<d0 → HasDerivAt (F u) (D u y) y) :
    ∃ ε r,0<ε ∧ ε<1 ∧ 0<r ∧ r<y0 ∧ ε<d0 ∧ r<d0 ∧
      (∀ u∈Icc 0 ε,0<F u (y0-r) ∧ F u (y0+r)<0) ∧
      ∀ u∈Icc 0 ε,∀ p∈Icc (y0-r) (y0+r),∀ q∈Icc (y0-r) (y0+r),
        (p-q)*(F u p-F u q)≤ -(α/2)*(p-q)^2 := by
  have hn : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,y0),D z.1 z.2< -(α/2) := hDc (Iio_mem_nhds (show D 0 y0< -(α/2) by rw [hD0]; linarith))
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hn
  let r:=min (d/2) (min (y0/2) (d0/2))
  have hr : 0<r := lt_min (div_pos hd (by norm_num)) (lt_min (div_pos hy0 (by norm_num)) (div_pos hd0 (by norm_num)))
  have hr0 : r<y0 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  have hrD0 : r<d0 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
  have hL : 0<F 0 (y0-r) := by rw [hF0]; nlinarith
  have hU : F 0 (y0+r)<0 := by rw [hF0]; nlinarith
  obtain ⟨dl,hdl,hl⟩ := Metric.mem_nhds_iff.mp (show ∀ᶠ z : ℝ×ℝ in 𝓝 (0,y0-r),0<F z.1 z.2 from (hFc (y0-r)) (Ioi_mem_nhds hL))
  obtain ⟨du,hdu,hu⟩ := Metric.mem_nhds_iff.mp (show ∀ᶠ z : ℝ×ℝ in 𝓝 (0,y0+r),F z.1 z.2<0 from (hFc (y0+r)) (Iio_mem_nhds hU))
  let ε:=min (min (1/2) (d0/2)) (min (d/2) (min (dl/2) (du/2)))
  have hε : 0<ε := lt_min (lt_min (by norm_num) (div_pos hd0 (by norm_num))) (lt_min (div_pos hd (by norm_num)) (lt_min (div_pos hdl (by norm_num)) (div_pos hdu (by norm_num))))
  have hε1 : ε<1 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num)
  have hεD0 : ε<d0 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hεd : ε≤d/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hεl : ε≤dl/2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεu : ε≤du/2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨ε,r,hε,hε1,hr,hr0,hεD0,hrD0,?_,?_⟩
  · intro u hu'
    have h1 : (u,y0-r)∈Metric.ball (0,y0-r) dl := by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,dist_self,max_eq_left (abs_nonneg _),abs_of_nonneg hu'.1]
      linarith [hu'.2]
    have h2 : (u,y0+r)∈Metric.ball (0,y0+r) du := by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,dist_self,max_eq_left (abs_nonneg _),abs_of_nonneg hu'.1]
      linarith [hu'.2]
    exact ⟨hl h1,hu h2⟩
  · intro u hu' p hp q hq
    have hD (z : ℝ) (hz : z∈Icc (y0-r) (y0+r)) : D u z≤ -(α/2) := by
      have hh : (u,z)∈Metric.ball (0,y0) d := by
        rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hu'.1,max_lt_iff,abs_lt]
        have hrD : r≤d/2 := min_le_left _ _
        exact ⟨by linarith [hu'.2],⟨by linarith [hz.1],by linarith [hz.2]⟩⟩
      exact (hball hh).le
    have hder' (z : ℝ) (hz : z∈Icc (y0-r) (y0+r)) : HasDerivAt (F u) (D u z) z :=
      hder u z (by rw [abs_of_nonneg hu'.1]; exact lt_of_le_of_lt hu'.2 hεD0) (abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
    let G:=fun z=>F u z+(α/2)*z
    have hG : ∀ z∈Icc (y0-r) (y0+r),HasDerivAt G (D u z+α/2) z := by
      intro z hz
      convert (hder' z hz).add ((hasDerivAt_id z).const_mul (α/2)) using 1
      · rfl
      · rw [mul_one]
    have hanti : AntitoneOn G (Icc (y0-r) (y0+r)) := by
      intro v hv w hw hvw
      rcases eq_or_lt_of_le hvw with he|he
      · rw [he]
      · apply derivative_nonpositive_endpoint G (fun z=>D u z+α/2) v w he
          (fun z hz=>(hG z ⟨le_trans hv.1 hz.1,le_trans hz.2 hw.2⟩).continuousAt.continuousWithinAt)
          (fun z hz=>hG z ⟨le_trans hv.1 hz.1.le,le_trans hz.2.le hw.2⟩)
        intro z hz
        linarith [hD z ⟨le_trans hv.1 hz.1.le,le_trans hz.2.le hw.2⟩]
    rcases le_total p q with h|h
    · have hGpq := hanti hp hq h
      unfold G at hGpq
      nlinarith [mul_nonneg (show 0≤q-p by linarith) (show 0≤F u p+(α/2)*p-(F u q+(α/2)*q) by linarith)]
    · have hGqp := hanti hq hp h
      unfold G at hGqp
      nlinarith [mul_nonneg (show 0≤p-q by linarith) (show 0≤F u q+(α/2)*q-(F u p+(α/2)*p) by linarith)]

end
end ViramelisIV
#print axioms ViramelisIV.regular_singular_contracting_box
