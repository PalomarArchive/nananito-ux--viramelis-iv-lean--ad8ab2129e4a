module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JointAncientProductDerivative

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_ancient_product_C1 (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (Y : ShootingFullParams→ℝ→ℝ) (ρ ε a b β L : ℝ)
    (hε : 0<ε) (hβ : 0<β) (hL : 0≤L)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 2 F z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY F z.1 z.2.1 z.2.2≤ -β)
    (hY : ∀ p∈closedBall p0 ρ,(∀ t≤0,Y p t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q) :
    ContDiffOn ℝ 1 (fun z:ShootingFullParams×ℝ=>Y z.1 z.2) (ball p0 ρ ×ˢ Iio (0:ℝ)) := by
  let S:=ball p0 ρ ×ˢ Iio (0:ℝ)
  let f:=fun z:ShootingFullParams×ℝ=>Y z.1 z.2
  let J:=jointAncientProductDerivative F Y ε
  have hDer:=joint_ancient_product_hasFDerivAt F p0 Y ρ ε a b β L hε hβ hL hCD hD hY hLip
  obtain ⟨C,hC,hP⟩:=joint_ancient_fderiv_lipschitz F p0 Y ρ ε a b β L hε hβ hL hCD hD hY hLip
  obtain ⟨B,hB,hTime⟩:=joint_ancient_fderiv_time_lipschitz F p0 Y ρ ε a b β L hε hβ hL hCD hD hY hLip
  let Dp:=fun p t=>fderiv ℝ (fun p=>Y p t) p
  let Dt:=fun p t=>F (p,ε*Real.exp t,Y p t)
  have hJ : ContinuousOn J S := by
    intro z hz
    let p:=z.1
    let t0:=z.2
    have hp : p∈ball p0 ρ := hz.1
    have ht0 : t0<0 := hz.2
    have hp' : p∈closedBall p0 ρ := ball_subset_closedBall hp
    let B0 : NNReal:=⟨B,hB⟩
    have hTL : LipschitzOnWith B0 (Dp p) (Iio (0:ℝ)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs t ht
      rw [dist_eq_norm,Real.dist_eq]
      exact hTime p hp s hs t ht
    have hT : ContinuousAt (Dp p) t0 := hTL.continuousOn.continuousAt (isOpen_Iio.mem_nhds ht0)
    have hDp : ContinuousAt (fun z:ShootingFullParams×ℝ=>Dp z.1 z.2) (p,t0) :=
      joint_ancient_uniform_continuousAt Dp p0 p ρ C t0 hp hC ht0 hT
        (fun q hq t ht=>by rw [dist_eq_norm]; exact hP t ht q hq p hp)
    have hYcont : ContinuousAt f (p,t0) := (hDer (p,t0) ⟨hp,ht0⟩).continuousAt
    have hu : ε*Real.exp t0∈Icc 0 ε := ⟨mul_nonneg hε.le (Real.exp_pos _).le,by have hh:=Real.exp_le_one_iff.mpr ht0.le; nlinarith⟩
    have hDt : ContinuousAt (fun z:ShootingFullParams×ℝ=>Dt z.1 z.2) (p,t0) := by
      have hZ : ContinuousAt (fun z:ShootingFullParams×ℝ=>(z.1,ε*Real.exp z.2,Y z.1 z.2)) (p,t0) :=
        continuousAt_fst.prodMk ((by fun_prop : Continuous (fun z:ShootingFullParams×ℝ=>ε*Real.exp z.2)).continuousAt.prodMk hYcont)
      have hF : ContinuousAt F (p,ε*Real.exp t0,Y p t0) := (hCD (p,ε*Real.exp t0,Y p t0) ⟨hp',hu,(hY p hp').1 t0 ht0.le⟩).continuousAt
      exact ContinuousAt.comp (f:=fun z:ShootingFullParams×ℝ=>(z.1,ε*Real.exp z.2,Y z.1 z.2)) (g:=F) hF hZ
    exact ((hDp.clm_comp continuousAt_const).add (hDt.smul continuousAt_const)).continuousWithinAt
  have hJ' : ContinuousOn (fderiv ℝ f) S := by
    apply hJ.congr
    intro z hz
    exact (hDer z hz).fderiv
  rw [show (1:WithTop ℕ∞)=0+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_ball.prod isOpen_Iio)]
  exact ⟨fun z hz=>(hDer z hz).differentiableAt.differentiableWithinAt,by norm_num,contDiffOn_zero.mpr hJ'⟩

end
end ViramelisIV
#print axioms ViramelisIV.joint_ancient_product_C1
