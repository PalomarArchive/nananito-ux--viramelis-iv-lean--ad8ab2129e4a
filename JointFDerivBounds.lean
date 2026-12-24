module
public import JointAncientOnBall
public import AncientLinearStability

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem joint_fderiv_box_bounds (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (ρ ε a b : ℝ)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 2 F z) :
    ∃ B≥0,∃ K : NNReal,(∀ z∈jointParameterBox p0 ρ ε a b,‖fderiv ℝ F z‖≤B) ∧
       LipschitzOnWith K (fderiv ℝ F) (jointParameterBox p0 ρ ε a b) := by
  let S:=jointParameterBox p0 ρ ε a b
  have hc : IsCompact S := (isCompact_closedBall p0 ρ).prod (isCompact_Icc.prod isCompact_Icc)
  have hcv : Convex ℝ S := (convex_closedBall p0 ρ).prod ((convex_Icc 0 ε).prod (convex_Icc a b))
  have hd : ContDiffOn ℝ 1 (fderiv ℝ F) S := by
    intro z hz
    exact ((hCD z hz).fderiv_right (m:=1) (by norm_num)).contDiffWithinAt
  obtain ⟨K,hK⟩:=hd.exists_lipschitzOnWith (by decide) hcv hc
  obtain ⟨B,hB⟩:=(hc.image_of_continuousOn hd.continuousOn.norm).bddAbove
  refine ⟨max B 0,le_max_right _ _,K,?_,hK⟩
  intro z hz
  exact le_trans (hB ⟨z,hz,rfl⟩) (le_max_left _ _)

theorem joint_fderiv_along_family_bound (F : ShootingFullParams×ℝ×ℝ→ℝ) (p q : ShootingFullParams)
    (u y z L : ℝ) (K : NNReal)
    (S : Set (ShootingFullParams×ℝ×ℝ))
    (hL : 0≤L) (hp : (p,u,y)∈S) (hq : (q,u,z)∈S) (hy : |y-z|≤L*dist p q)
    (hK : LipschitzOnWith K (fderiv ℝ F) S) :
    ‖fderiv ℝ F (p,u,y)-fderiv ℝ F (q,u,z)‖≤(K:ℝ)*(L+1)*dist p q := by
  have hh:=hK.dist_le_mul (p,u,y) hp (q,u,z) hq
  rw [dist_eq_norm] at hh
  change _≤(K:ℝ)*max (dist p q) (max (dist u u) (dist y z)) at hh
  rw [dist_self, max_eq_right dist_nonneg,Real.dist_eq] at hh
  have hmax : max (dist p q) |y-z|≤(L+1)*dist p q := by
    apply max_le
    · nlinarith [mul_nonneg hL (dist_nonneg : 0≤dist p q)]
    · exact hy.trans (by nlinarith [dist_nonneg (x:=p) (y:=q)])
  exact hh.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmax K.coe_nonneg)

theorem joint_fderiv_apply_bound (F : ShootingFullParams×ℝ×ℝ→ℝ) (z : ShootingFullParams×ℝ×ℝ) (h : ShootingFullParams) (B : ℝ)
    (hB : ‖fderiv ℝ F z‖≤B) :
    |fderiv ℝ F z (h,0,0)|≤B*‖h‖ := by
  have hh:=(fderiv ℝ F z).le_opNorm (h,0,0)
  have hnorm : ‖(h,(0:ℝ),(0:ℝ))‖=‖h‖ := by
    change max ‖h‖ (max ‖(0:ℝ)‖ ‖(0:ℝ)‖)=‖h‖
    simp
  rw [Real.norm_eq_abs,hnorm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

theorem joint_fderiv_difference_apply_bound (F : ShootingFullParams×ℝ×ℝ→ℝ) (z w : ShootingFullParams×ℝ×ℝ) (h : ShootingFullParams) (B : ℝ)
    (hB : ‖fderiv ℝ F z-fderiv ℝ F w‖≤B) :
    |fderiv ℝ F z (h,0,0)-fderiv ℝ F w (h,0,0)|≤B*‖h‖ := by
  have hh:=(fderiv ℝ F z-fderiv ℝ F w).le_opNorm (h,0,0)
  have hnorm : ‖(h,(0:ℝ),(0:ℝ))‖=‖h‖ := by
    change max ‖h‖ (max ‖(0:ℝ)‖ ‖(0:ℝ)‖)=‖h‖
    simp
  rw [Real.norm_eq_abs,sub_apply,hnorm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

theorem joint_fderiv_height_difference_bound (F : ShootingFullParams×ℝ×ℝ→ℝ) (z w : ShootingFullParams×ℝ×ℝ) (B : ℝ)
    (hB : ‖fderiv ℝ F z-fderiv ℝ F w‖≤B) :
    |jointPartialY F z.1 z.2.1 z.2.2-jointPartialY F w.1 w.2.1 w.2.2|≤B := by
  have hh:=(fderiv ℝ F z-fderiv ℝ F w).le_opNorm (0,0,1)
  have hnorm : ‖((0:ShootingFullParams),(0:ℝ),(1:ℝ))‖=1 := by simp [Prod.norm_def]
  rw [hnorm,mul_one,Real.norm_eq_abs,sub_apply] at hh
  exact hh.trans hB

end
end ViramelisIV
#print axioms ViramelisIV.joint_fderiv_box_bounds
#print axioms ViramelisIV.joint_fderiv_along_family_bound
#print axioms ViramelisIV.joint_fderiv_apply_bound
#print axioms ViramelisIV.joint_fderiv_difference_apply_bound
#print axioms ViramelisIV.joint_fderiv_height_difference_bound
