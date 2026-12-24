module
public import FiniteApproxVariation
public import TripleUniformRemainder

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem compact_convex_uniform_fderiv_remainder {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : E→G) (C : Set E) (hC : IsCompact C) (hcv : Convex ℝ C)
    (hCD : ∀ z∈C,ContDiffAt ℝ 1 F z) :
    ∀ e>0,∃ δ>0,∀ x∈C,∀ y∈C,dist y x<δ →
      ‖F y-F x-(fderiv ℝ F x) (y-x)‖≤e*‖y-x‖ := by
  intro e he
  have hc : ContinuousOn (fderiv ℝ F) C := fun z hz=>(hCD z hz).continuousAt_fderiv (by norm_num) |>.continuousWithinAt
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp (hC.uniformContinuousOn_of_continuous hc) e he
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy hxy
  let S:=C ∩ ball x δ
  have hs : Convex ℝ S := hcv.inter (convex_ball x δ)
  have hxs : x∈S := ⟨hx,mem_ball_self hδ⟩
  have hys : y∈S := ⟨hy,hxy⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le' (s:=S) (fun z hz=>(hCD z hz.1).differentiableAt (by norm_num))
    (fun z hz=>by
      have hh := hU z hz.1 x hx hz.2
      rw [dist_eq_norm] at hh
      exact hh.le
      ) hs hxs hys

end
end ViramelisIV
#print axioms ViramelisIV.compact_convex_uniform_fderiv_remainder
