module
public import JointFiniteFDerivLipschitz

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem joint_finite_family_C1 (F : ShootingFullParams×(ℝ×ℝ)→(ℝ×ℝ)) (I : ShootingFullParams→(ℝ×ℝ))
    (p0 : ShootingFullParams) (Y : ShootingFullParams→ℝ→(ℝ×ℝ)) (S : Set (ℝ×ℝ)) (ρ T L : ℝ)
    (hS : IsCompact S) (hcv : Convex ℝ S) (hT : 0<T) (hL : 0≤L)
    (hCD : ∀ z∈closedBall p0 ρ ×ˢ S,ContDiffAt ℝ 2 F z)
    (hY : ∀ q∈closedBall p0 ρ,∀ t∈Icc 0 T,Y q t∈S ∧ HasDerivAt (Y q) (F (q,Y q t)) t)
    (hLip : ∀ q∈closedBall p0 ρ,∀ v∈closedBall p0 ρ,∀ t∈Icc 0 T,‖Y q t-Y v t‖≤L*dist q v)
    (hI : ∀ p∈closedBall p0 ρ,ContDiffAt ℝ 2 I p)
    (hIeq : ∀ p∈closedBall p0 ρ,Y p 0=I p) :
    ∀ t∈Icc 0 T,ContDiffOn ℝ 1 (fun p=>Y p t) (ball p0 ρ) := by
  intro t ht
  have hCD1 : ∀ z∈closedBall p0 ρ ×ˢ S,ContDiffAt ℝ 1 F z := fun z hz=>(hCD z hz).of_le (by norm_num)
  have h0 (p : ShootingFullParams) (hp : p∈ball p0 ρ) := joint_finite_initial_fderiv_eq I Y p0 p ρ hp hIeq
    ((hI p (ball_subset_closedBall hp)).differentiableAt (by norm_num))
  obtain ⟨hDiff,_⟩:=joint_finite_variations_on_ball F p0 Y S ρ T L hS hcv hT hL hCD1 hY hLip
    (fun p hp=>(h0 p hp).differentiableAt)
  obtain ⟨C,hC,hLip'⟩:=joint_finite_fderiv_lipschitz F I p0 Y S ρ T L hS hcv hT hL hCD hY hLip hI hIeq
  let K : NNReal:=⟨C,hC⟩
  have hcd : LipschitzOnWith K (fderiv ℝ (fun p=>Y p t)) (ball p0 ρ) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [dist_eq_norm]
    exact hLip' t ht p hp q hq
  rw [show (1:WithTop ℕ∞)=0+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  exact ⟨fun p hp=>(hDiff p hp t ht).differentiableWithinAt,by norm_num,contDiffOn_zero.mpr hcd.continuousOn⟩

end
end ViramelisIV
#print axioms ViramelisIV.joint_finite_family_C1
