module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import ShootingPicardLipschitz
public import ShootingPicardSegmentFixed
public import JointAncientSmoothTail0

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 1000000

theorem shooting_picard_segment_smooth (p0 p:ShootingFullParams) (ρ T s A N δ:ℝ)
    (D L Lp:ℝ≥0) (Y:ShootingFullParams→ℝ→(ℝ×ℝ))
    (hp:p∈ball p0 ρ) (hA:0<A) (hδ:0<δ)
    (hseg:∀ v∈Icc (0:ℝ) 1,s+(D:ℝ)*v∈Icc 0 T)
    (hC:∀ q∈closedBall p0 ρ,ContinuousOn (Y q) (Icc 0 T))
    (hgood:∀ q∈closedBall p0 ρ,0<center q.1 ∧ center q.1<1 ∧ N<center q.1 ∧ 0<q.2.2.1)
    (hY:∀ q∈closedBall p0 ρ,∀ t∈Icc 0 T,Y q t∈Icc (0:ℝ) 1 ×ˢ Icc A N ∧ HasDerivAt (Y q) (jointFullShootingField (q,Y q t)) t)
    (hLip:∀ q∈closedBall p0 ρ,∀ q'∈closedBall p0 ρ,∀ t∈Icc 0 T,dist (Y q t) (Y q' t)≤Lp*dist q q')
    (hFieldLip:LipschitzOnWith L (fun v=>jointFullShootingField (p,v)) (Icc (0:ℝ) 1 ×ˢ Icc A N))
    (hsmall:(D:ℝ)*(L:ℝ)<1)
    (hInit:ContDiffAt ℝ (⊤:ℕ∞) (fun q=>Y q s) p)
    (hbase:∀ v∈Icc (0:ℝ) 1,Y p (s+(D:ℝ)*v)∈Icc δ (1-δ) ×ˢ Icc (A+δ) (N-δ)) :
    ContDiffAt ℝ (⊤:ℕ∞) (fun q=>Y q (s+(D:ℝ))) p := by
  let W:=shotPathSegment p0 ρ T s D Y hseg hC
  have hp' := ball_subset_closedBall hp
  have hdom : closedBall p0 ρ∈𝓝 p := mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
  have hWbox : W p∈shootingPathBox A N := by
    intro v
    rw [shot_path_segment_eval p0 ρ T s D Y hseg hC p hp']
    exact (hY p hp' _ (hseg v v.2)).1
  have hWmargin (v:SmoothUnitInterval) : ((W p).1 v,(W p).2 v)∈Icc δ (1-δ) ×ˢ Icc (A+δ) (N-δ) := by
    rw [shot_path_segment_eval p0 ρ T s D Y hseg hC p hp']
    exact hbase v v.2
  have hh:=hgood p hp'
  obtain ⟨hm,hg⟩:=shot_cm_denominators_on_box p (W p) A N hA hh.2.2.1 hh.2.1 hh.2.2.2 hWbox
  have hG:=shooting_picard_map_smooth (fun q=>Y q s) D (p,W p) hInit hh.1.ne' hm hg
  have hKlip:=shooting_picard_map_lipschitz (fun q=>Y q s) p A N D L hA hh.2.2.1 hh.2.1 hh.2.2.2 hFieldLip
  have hWc : ContinuousAt W p :=
    (shot_path_segment_lipschitz p0 ρ T s D Y hseg hC Lp hLip).continuousOn.continuousAt hdom
  have hfix : ∀ᶠ q in 𝓝 p,shootingPicardMap (fun q=>Y q s) D (q,W q)=W q := by
    filter_upwards [hdom] with q hq
    have hqg := hgood q hq
    exact shooting_picard_segment_fixed p0 ρ T s D A N Y hseg hC q hq hA hqg.2.2.1 hqg.2.1 hqg.2.2.2 (hY q hq)
  have hWs:=smooth_parameter_fixed_point_of_local_lipschitz (shootingPicardMap (fun q=>Y q s) D) W p hG hWc (D*L)
    (by exact hsmall) (shootingPathBox A N) (shooting_path_box_mem_nhds _ _ _ _ hδ hWmargin) hKlip hfix
  let v:SmoothUnitInterval:=⟨1,by norm_num⟩
  have hE1 : ContDiffAt ℝ (⊤:ℕ∞) (fun q=>(W q).1 v) p :=
    ((saddleUnitEvalCLM v).contDiff.contDiffAt).comp p hWs.fst
  have hE2 : ContDiffAt ℝ (⊤:ℕ∞) (fun q=>(W q).2 v) p :=
    ((saddleUnitEvalCLM v).contDiff.contDiffAt).comp p hWs.snd
  have he : (fun q=>Y q (s+(D:ℝ)))=ᶠ[𝓝 p] (fun q=>((W q).1 v,(W q).2 v)) := by
    filter_upwards [hdom] with q hq
    have hh := shot_path_segment_eval p0 ρ T s D Y hseg hC q hq v
    change ((W q).1 v,(W q).2 v)=Y q (s+(D:ℝ)*1) at hh
    simpa only [mul_one] using hh.symm
  exact (hE1.prodMk hE2).congr_of_eventuallyEq he

end
end ViramelisIV
#print axioms ViramelisIV.shooting_picard_segment_smooth
