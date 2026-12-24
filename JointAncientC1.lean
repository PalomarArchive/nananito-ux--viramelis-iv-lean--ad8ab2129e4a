module
public import JointAncientFDerivLipschitz

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem joint_ancient_family_C1 (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (Y : ShootingFullParams→ℝ→ℝ) (ρ ε a b β L : ℝ)
    (hε : 0<ε) (hβ : 0<β) (hL : 0≤L)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 2 F z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY F z.1 z.2.1 z.2.2≤ -β)
    (hY : ∀ p∈closedBall p0 ρ,(∀ t≤0,Y p t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q) :
    ∀ t<0,ContDiffOn ℝ 1 (fun p=>Y p t) (ball p0 ρ) := by
  intro t ht
  have hCD1 : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 F z :=
    fun z hz=>(hCD z hz).of_le (by norm_num)
  have hDiff:=joint_ancient_differentiable_on_ball F p0 Y ρ ε a b β L hε hβ hL hCD1 hD hY hLip
  obtain ⟨C,hC,hLip'⟩:=joint_ancient_fderiv_lipschitz F p0 Y ρ ε a b β L hε hβ hL hCD hD hY hLip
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
#print axioms ViramelisIV.joint_ancient_family_C1
