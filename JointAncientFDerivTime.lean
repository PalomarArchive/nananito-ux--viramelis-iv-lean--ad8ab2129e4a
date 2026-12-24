module
public import JointAncientJointContinuity
public import JointFDerivBounds

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_ancient_fderiv_time_lipschitz (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (Y : ShootingFullParams→ℝ→ℝ) (ρ ε a b β L : ℝ)
    (hε : 0<ε) (hβ : 0<β) (hL : 0≤L)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 2 F z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY F z.1 z.2.1 z.2.2≤ -β)
    (hY : ∀ p∈closedBall p0 ρ,(∀ t≤0,Y p t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q) :
    ∃ C≥0,∀ p∈ball p0 ρ,∀ s<0,∀ t<0,
      ‖fderiv ℝ (fun p=>Y p s) p-fderiv ℝ (fun p=>Y p t) p‖≤C*|s-t| := by
  obtain ⟨B,hB,K,hBd,hK⟩:=joint_fderiv_box_bounds F p0 ρ ε a b hCD
  let C:=B*(L+1)
  have hC : 0≤C := by unfold C; positivity
  have hCD1 : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 F z :=
    fun z hz=>(hCD z hz).of_le (by norm_num)
  have hDiff:=joint_ancient_differentiable_on_ball F p0 Y ρ ε a b β L hε hβ hL hCD1 hD hY hLip
  have hVar:=joint_ancient_variations_on_ball F p0 Y ρ ε a b β L hε hβ hL hCD1 hD hY hLip
  let L0 : NNReal:=⟨L,hL⟩
  have hYL (t : ℝ) (ht : t<0) : LipschitzOnWith L0 (fun p=>Y p t) (closedBall p0 ρ) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [Real.dist_eq]
    exact hLip p hp q hq t ht
  have hYB (p : ShootingFullParams) (hp : p∈ball p0 ρ) (t : ℝ) (ht : t<0) :
      ‖fderiv ℝ (fun p=>Y p t) p‖≤L :=
    norm_fderiv_le_of_lipschitzOn ℝ (mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall) (hYL t ht)
  refine ⟨C,hC,?_⟩
  intro p hp s hs t ht
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (abs_nonneg _))
  intro h
  obtain ⟨V,U,hU,hVU,hVp,hVd⟩:=hVar p hp h
  have hVeq (v : ℝ) (hv : v<0) : V v=(fderiv ℝ (fun p=>Y p v) p) h :=
    joint_ancient_variation_fderiv Y p h v (V v) (hDiff p hp v hv) (hVp v hv)
  have hp' : p∈closedBall p0 ρ := ball_subset_closedBall hp
  let z:=fun t=>(p,ε*Real.exp t,Y p t)
  have hz (v : ℝ) (hv : v<0) : z v∈jointParameterBox p0 ρ ε a b := by
    have hu : ε*Real.exp v∈Icc 0 ε := ⟨mul_nonneg hε.le (Real.exp_pos _).le,by have hh:=Real.exp_le_one_iff.mpr hv.le; nlinarith⟩
    exact ⟨hp',hu,(hY p hp').1 v hv.le⟩
  have hVbd (v : ℝ) (hv : v<0) : |V v|≤L*‖h‖ := by
    rw [hVeq v hv]
    exact ((fderiv ℝ (fun p=>Y p v) p).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hYB p hp v hv) (norm_nonneg _))
  have hA (v : ℝ) (hv : v<0) : |jointPartialY F p (ε*Real.exp v) (Y p v)|≤B := by
    have hh := (fderiv ℝ F (z v)).le_opNorm (0,0,1)
    have hn : ‖((0:ShootingFullParams),(0:ℝ),(1:ℝ))‖=1 := by simp [Prod.norm_def]
    rw [hn,mul_one,Real.norm_eq_abs] at hh
    exact hh.trans (hBd (z v) (hz v hv))
  have hderbd : ∀ v<0,‖deriv V v‖≤C*‖h‖ := by
    intro v hv
    rw [(hVd v hv).deriv,Real.norm_eq_abs]
    have hD' := joint_fderiv_apply_bound F (z v) h B (hBd (z v) (hz v hv))
    calc _ ≤ |jointPartialY F p (ε*Real.exp v) (Y p v)*V v|+|(fderiv ℝ F (z v)) (h,0,0)| := abs_add_le _ _
         _ ≤ B*(L*‖h‖)+B*‖h‖ := by
           rw [abs_mul]
           exact add_le_add (mul_le_mul (hA v hv) (hVbd v hv) (abs_nonneg _) hB) hD'
         _ = _ := by unfold C; ring
  have hh:= (convex_Iio (0:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=V) (fun v hv=>(hVd v hv).differentiableAt) hderbd ht hs
  rw [sub_apply,←hVeq s hs,←hVeq t ht]
  rw [Real.norm_eq_abs] at hh ⊢
  exact hh.trans (by ring_nf; exact le_rfl)

end
end ViramelisIV
#print axioms ViramelisIV.joint_ancient_fderiv_time_lipschitz
