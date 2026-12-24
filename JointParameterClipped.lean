module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JointParameterGood

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem joint_clipped_family_local (A N hi j : ℝ) (p0 : CriticalParams)
    (hA : 0<A) (h0 : jointParameterGood A N hi j p0) :
    ∃ (R : ℝ) (Z : CriticalParams→ℝ→ℝ→ℝ×ℝ),0<R ∧
      (∀ p,dist p p0≤R → jointParameterGood A N hi j p) ∧
      (∀ p,dist p p0≤R → ∀ k,Z p k 0=(shootingF (center p.1) k (leftThreshold p.1),leftThreshold p.1) ∧
        ∀ t,HasDerivAt (Z p k) (clippedShootingField A N (center p.1) (height p.1) p.2.1 k p.2.2 (Z p k t)) t) ∧
      (∀ T≥0,∀ e>0,∃ δ>0,∀ p,dist p p0<δ → dist p p0≤R ∧
        ∀ t∈Icc 0 T,dist (Z p j t) (Z p0 j t)<e) := by
  obtain ⟨R,hR,hgood⟩ := joint_parameter_good_local A N hi j p0 h0
  have hex (p : CriticalParams) : ∃ Z : ℝ→ℝ→ℝ×ℝ, dist p p0≤R →
      ∀ k,Z k 0=(shootingF (center p.1) k (leftThreshold p.1),leftThreshold p.1) ∧
        ∀ t,HasDerivAt (Z k) (clippedShootingField A N (center p.1) (height p.1) p.2.1 k p.2.2 (Z k t)) t := by
    by_cases hp : dist p p0≤R
    · have h := hgood p hp
      obtain ⟨hb,hb1,ha,hl,hnj,hnh,hN,hNb,hAN,_,_,_,_⟩ := joint_parameter_good_geometry A N hi j p hA h
      obtain ⟨Z,hZ⟩ := clipped_shooting_family_exists A N (center p.1) (height p.1) p.2.1 p.2.2 (leftThreshold p.1)
        ⟨hb,hb1⟩ hA hAN hNb h.2.2.2.2.1
      exact ⟨Z,fun _=>hZ⟩
    · exact ⟨fun _ _=>0,fun h=>False.elim (hp h)⟩
  choose Z hZ using hex
  have hp0 : dist p0 p0≤R := by simpa using hR.le
  obtain ⟨hb,hb1,ha,hl,hnj,hnh,hN,hNb,hAN,_,_,_,_⟩ := joint_parameter_good_geometry A N hi j p0 hA h0
  have hη : 0<p0.2.2 := h0.2.2.2.2.1
  let F:=jointShootingRaw j
  have hFC : ContinuousOn F (closedBall p0 R ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc A N)) := by
    intro z hz
    obtain ⟨hb',hb1',_,_,_,_,_,hNb',_,_,_,_,_⟩ := joint_parameter_good_geometry A N hi j z.1 hA (hgood z.1 hz.1)
    exact (joint_shooting_raw_continuous j z ⟨hb',hb1'⟩ (hgood z.1 hz.1).2.2.2.2.1
      ⟨lt_of_lt_of_le hA hz.2.2.1,lt_of_le_of_lt hz.2.2.2 hNb'⟩).continuousWithinAt
  have hi0 : ContinuousAt (fun p=>Z p j 0) p0 := by
    let a:=fun p : CriticalParams=>leftThreshold p.1
    let b:=fun p : CriticalParams=>center p.1
    have haC : ContinuousAt a p0 := by unfold a leftThreshold; fun_prop
    have hbC : ContinuousAt b p0 := by unfold b center; fun_prop
    have hba : a p0<b p0 := by linarith [hl,hnj,hnh,hN,hNb]
    have h0C : ContinuousAt (fun p=>1/(2*b p)) p0 := continuousAt_const.div (hbC.const_mul 2)
      (by change (2:ℝ)*b p0≠0; exact mul_ne_zero (by norm_num) hb.ne')
    have hF0 : ContinuousAt (fun p=>shootingF (b p) j (a p)) p0 := by
      unfold shootingF shootingH
      exact h0C.add ((h0C.sub continuousAt_const).mul (haC.div (hbC.sub haC) (sub_ne_zero.mpr hba.ne')))
    have h := hF0.prodMk haC
    have he : (fun p=>Z p j 0) =ᶠ[𝓝 p0] (fun p=>(shootingF (b p) j (a p),a p)) := by
      filter_upwards [Metric.ball_mem_nhds p0 hR] with p hp
      exact (hZ p (le_of_lt (Metric.mem_ball.mp hp)) j).1
    exact h.congr_of_eventuallyEq he
  obtain ⟨K,L,hLip,_⟩ := clampRect_extension (shootingVector (center p0.1) (height p0.1) p0.2.1 j p0.2.2) A N hAN
    (shootingVector_contDiffOn (center p0.1) (height p0.1) p0.2.1 j p0.2.2 A N ⟨hb,hb1⟩ hA hNb hη)
  have hZ' (p : CriticalParams) (hp : dist p p0≤R) (t : ℝ) :
      HasDerivAt (Z p j) (F (p,clampRect A N (Z p j t))) t := (hZ p hp j).2 t
  refine ⟨R,Z,hR,hgood,hZ,?_⟩
  intro T hT e he
  obtain ⟨δ,hδ,hU⟩ := compact_field_path_uniform F (fun p=>Z p j) p0 R A N T K hR hAN hT hFC hLip hi0
    (hZ' p0 hp0) hZ' e he
  exact ⟨min δ R,lt_min hδ hR,fun p hp=>⟨(lt_of_lt_of_le hp (min_le_right _ _)).le,hU p (lt_of_lt_of_le hp (min_le_left _ _))⟩⟩

end
end ViramelisIV
#print axioms ViramelisIV.joint_clipped_family_local