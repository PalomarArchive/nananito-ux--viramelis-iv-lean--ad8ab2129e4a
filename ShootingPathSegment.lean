module
public import ShootingPicardSmooth
public import JointAncientCompactAtFamily

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem shooting_path_box_mem_nhds (W:ShotPaths) (A N δ:ℝ)
    (hδ:0<δ)
    (hW:∀ v:SmoothUnitInterval,(W.1 v,W.2 v)∈Icc δ (1-δ) ×ˢ Icc (A+δ) (N-δ)) :
    shootingPathBox A N∈𝓝 W := by
  apply mem_of_superset (Metric.ball_mem_nhds W hδ)
  intro V hV t
  have hh:=mem_ball.mp hV
  rw [dist_eq_norm] at hh
  have hx:(‖V.1-W.1‖:ℝ)<δ := lt_of_le_of_lt (le_max_left _ _) hh
  have hm:(‖V.2-W.2‖:ℝ)<δ := lt_of_le_of_lt (le_max_right _ _) hh
  have hxt := (V.1-W.1).norm_coe_le_norm t
  have hmt := (V.2-W.2).norm_coe_le_norm t
  change ‖V.1 t-W.1 t‖≤‖V.1-W.1‖ at hxt
  change ‖V.2 t-W.2 t‖≤‖V.2-W.2‖ at hmt
  rw [Real.norm_eq_abs] at hxt hmt
  have h1 := abs_lt.mp (lt_of_le_of_lt hxt hx)
  have h2 := abs_lt.mp (lt_of_le_of_lt hmt hm)
  exact ⟨⟨by linarith [(hW t).1.1],by linarith [(hW t).1.2]⟩,⟨by linarith [(hW t).2.1],by linarith [(hW t).2.2]⟩⟩

def shotPathSegment (p0:ShootingFullParams) (ρ T s D:ℝ)
    (Y:ShootingFullParams→ℝ→(ℝ×ℝ))
    (hseg:∀ v∈Icc (0:ℝ) 1,s+D*v∈Icc 0 T)
    (hC:∀ p∈closedBall p0 ρ,ContinuousOn (Y p) (Icc 0 T)) (p:ShootingFullParams) : ShotPaths := by
  classical
  exact if hp:p∈closedBall p0 ρ then
    let V : C(SmoothUnitInterval,ℝ×ℝ) :=
      ⟨fun v=>Y p (s+D*v.val),by
        have hcv : Continuous (fun v:SmoothUnitInterval=>s+D*v.val) := by fun_prop
        exact (hC p hp).comp_continuous hcv (fun v=>hseg v v.2)⟩
    (⟨fun v=>(V v).1,continuous_fst.comp V.continuous⟩,⟨fun v=>(V v).2,continuous_snd.comp V.continuous⟩)
  else 0

theorem shot_path_segment_eval (p0:ShootingFullParams) (ρ T s D:ℝ)
    (Y:ShootingFullParams→ℝ→(ℝ×ℝ))
    (hseg:∀ v∈Icc (0:ℝ) 1,s+D*v∈Icc 0 T)
    (hC:∀ p∈closedBall p0 ρ,ContinuousOn (Y p) (Icc 0 T))
    (p:ShootingFullParams) (hp:p∈closedBall p0 ρ) (v:SmoothUnitInterval) :
    ((shotPathSegment p0 ρ T s D Y hseg hC p).1 v,(shotPathSegment p0 ρ T s D Y hseg hC p).2 v)=Y p (s+D*v.val) := by
  unfold shotPathSegment
  rw [dite_eq_left hp]
  rfl

theorem shot_path_segment_lipschitz (p0:ShootingFullParams) (ρ T s D:ℝ)
    (Y:ShootingFullParams→ℝ→(ℝ×ℝ))
    (hseg:∀ v∈Icc (0:ℝ) 1,s+D*v∈Icc 0 T)
    (hC:∀ p∈closedBall p0 ρ,ContinuousOn (Y p) (Icc 0 T)) (L:ℝ≥0)
    (hLip : ∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t∈Icc 0 T,dist (Y p t) (Y q t)≤L*dist p q) :
    LipschitzOnWith L (shotPathSegment p0 ρ T s D Y hseg hC) (closedBall p0 ρ) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  rw [dist_eq_norm]
  let W:=shotPathSegment p0 ρ T s D Y hseg hC
  change ‖W p-W q‖≤_
  have hpt (v:SmoothUnitInterval) : max ‖(W p).1 v-(W q).1 v‖ ‖(W p).2 v-(W q).2 v‖≤(L:ℝ)*dist p q := by
    have hh := hLip p hp q hq _ (hseg v v.2)
    rw [←shot_path_segment_eval p0 ρ T s D Y hseg hC p hp v,←shot_path_segment_eval p0 ρ T s D Y hseg hC q hq v,
      Prod.dist_eq,dist_eq_norm,dist_eq_norm] at hh
    exact hh
  change max ‖(W p).1-(W q).1‖ ‖(W p).2-(W q).2‖≤_
  apply max_le
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro v
    exact le_trans (le_max_left _ _) (hpt v)
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro v
    exact le_trans (le_max_right _ _) (hpt v)

end
end ViramelisIV
#print axioms ViramelisIV.shooting_path_box_mem_nhds
#print axioms ViramelisIV.shot_path_segment_eval
#print axioms ViramelisIV.shot_path_segment_lipschitz
