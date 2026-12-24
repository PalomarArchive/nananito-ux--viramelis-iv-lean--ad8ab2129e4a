module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JointAncientTimeLipschitz
public import GenericLineFrechet
public import MovingTimeVariation

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

def jointAncientProductDerivative (F : ShootingFullParams×ℝ×ℝ→ℝ) (Y : ShootingFullParams→ℝ→ℝ) (ε : ℝ)
    (z : ShootingFullParams×ℝ) : (ShootingFullParams×ℝ)→L[ℝ] ℝ :=
  (fderiv ℝ (fun p=>Y p z.2) z.1).comp (ContinuousLinearMap.fst ℝ ShootingFullParams ℝ) +
    F (z.1,ε*Real.exp z.2,Y z.1 z.2) • (ContinuousLinearMap.snd ℝ ShootingFullParams ℝ)

theorem joint_ancient_product_hasFDerivAt (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (Y : ShootingFullParams→ℝ→ℝ) (ρ ε a b β L : ℝ)
    (hε : 0<ε) (hβ : 0<β) (hL : 0≤L)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 2 F z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY F z.1 z.2.1 z.2.2≤ -β)
    (hY : ∀ p∈closedBall p0 ρ,(∀ t≤0,Y p t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q) :
    ∀ z∈ball p0 ρ ×ˢ Iio (0:ℝ),
      HasFDerivAt (fun z:ShootingFullParams×ℝ=>Y z.1 z.2) (jointAncientProductDerivative F Y ε z) z := by
  intro z hz
  let p:=z.1
  let t0:=z.2
  have hp : p∈ball p0 ρ := hz.1
  have ht0 : t0<0 := hz.2
  have hp' : p∈closedBall p0 ρ := ball_subset_closedBall hp
  have hCD1 : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 F z :=
    fun z hz=>(hCD z hz).of_le (by norm_num)
  have hDiff:=joint_ancient_differentiable_on_ball F p0 Y ρ ε a b β L hε hβ hL hCD1 hD hY hLip
  obtain ⟨B,hB,hTime⟩:=joint_ancient_time_lipschitz F p0 Y ρ ε a b hε (fun z hz=>(hCD z hz).continuousAt) hY
  obtain ⟨r,hr,hProdLip⟩:=joint_ancient_local_product_lipschitz Y p0 p ρ L B t0 hp ht0 hL hB hLip hTime
  let D:=fun p t=>F (p,ε*Real.exp t,Y p t)
  have hYcont : ContinuousAt (fun z:ShootingFullParams×ℝ=>Y z.1 z.2) (p,t0) :=
    joint_ancient_uniform_continuousAt Y p0 p ρ L t0 hp hL ht0 ((hY p hp').2 t0 ht0).continuousAt
       (fun q hq t ht=>by rw [Real.dist_eq]; exact hLip q (ball_subset_closedBall hq) p hp' t ht)
  have hu : ε*Real.exp t0∈Icc 0 ε := ⟨mul_nonneg hε.le (Real.exp_pos _).le,by have hh:=Real.exp_le_one_iff.mpr ht0.le; nlinarith⟩
  have hDcont : ContinuousAt (fun z:ShootingFullParams×ℝ=>D z.1 z.2) (p,t0) := by
    have hZ : ContinuousAt (fun z:ShootingFullParams×ℝ=>(z.1,ε*Real.exp z.2,Y z.1 z.2)) (p,t0) :=
      continuousAt_fst.prodMk ((by fun_prop : Continuous (fun z:ShootingFullParams×ℝ=>ε*Real.exp z.2)).continuousAt.prodMk hYcont)
    have hF : ContinuousAt F (p,ε*Real.exp t0,Y p t0) := (hCD (p,ε*Real.exp t0,Y p t0) ⟨hp',hu,(hY p hp').1 t0 ht0.le⟩).continuousAt
    exact ContinuousAt.comp (f:=fun z:ShootingFullParams×ℝ=>(z.1,ε*Real.exp z.2,Y z.1 z.2)) (g:=F) hF hZ
  apply finite_dimensional_lipschitz_line_to_fderiv_generic _ z (jointAncientProductDerivative F Y ε z) r (L+B) hr (add_nonneg hL hB) hProdLip
  intro h
  let hP:=h.1
  let hT:=h.2
  let Z:=fun a:ℝ=>Y (p+a • hP)
  let E:=fun (a t : ℝ)=>D (p+a • hP) t
  let σ:=fun a:ℝ=>t0+a*hT
  let δ:=(ρ-dist p p0)/(‖hP‖+1)
  have hδ : 0<δ := div_pos (sub_pos.mpr (mem_ball.mp hp)) (by positivity)
  have hP' (a : ℝ) (ha : |a|<δ) : p+a • hP∈closedBall p0 ρ := by
    have hh := dist_triangle (p+a • hP) p p0
    rw [show dist (p+a • hP) p=|a| * ‖hP‖ by rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]] at hh
    have h1:=mul_le_mul_of_nonneg_right ha.le (norm_nonneg hP)
    have heq : δ*(‖hP‖+1)=ρ-dist p p0 := by unfold δ; field_simp
    exact mem_closedBall.mpr (by linarith)
  have hZ : ∀ a,|a|<δ→∀ t<0,HasDerivAt (Z a) (E a t) t := fun a ha t ht=>(hY _ (hP' a ha)).2 t ht
  have hE : ContinuousAt (fun z:ℝ×ℝ=>E z.1 z.2) (0,t0) := by
    have hh : ContinuousAt (fun z:ℝ×ℝ=>(p+z.1 • hP,z.2)) (0,t0) := by fun_prop
    have hD' : ContinuousAt (fun z:ShootingFullParams×ℝ=>D z.1 z.2) (p+(0:ℝ) • hP,t0) := by simpa only [zero_smul,add_zero] using hDcont
    exact ContinuousAt.comp (f:=fun z:ℝ×ℝ=>(p+z.1 • hP,z.2)) (g:=fun z:ShootingFullParams×ℝ=>D z.1 z.2) hD' hh
  have hσ0 : σ 0=t0 := by simp [σ]
  have hσ : HasDerivAt σ hT 0 := by
    convert ((hasDerivAt_id (0:ℝ)).mul_const hT).const_add t0 using 1 <;> simp [σ,id_eq]
  have hh : HasDerivAt (fun a:ℝ=>p+a • hP) hP 0 := by
    convert ((hasDerivAt_id (0:ℝ)).smul_const hP).const_add p using 1 <;> simp [id_eq]
  have hf : HasFDerivAt (fun q=>Y q t0) (fderiv ℝ (fun p=>Y p t0) p) (p+(0:ℝ) • hP) := by
    simpa only [zero_smul,add_zero] using (hDiff p hp t0 ht0).hasFDerivAt
  have hv:=hf.comp_hasDerivAt 0 hh
  have hmove := scalar_moving_time_variation Z E σ δ t0 ((fderiv ℝ (fun p=>Y p t0) p) hP) hT hδ ht0 hZ hE hσ0 hσ hv
  change HasDerivAt (fun a:ℝ=>Y (p+a • hP) (t0+a*hT)) ((fderiv ℝ (fun p=>Y p t0) p) hP + F (p,ε*Real.exp t0,Y p t0)*hT) 0
  simpa only [Z,σ,E,D,zero_smul,add_zero,mul_comm] using hmove

end
end ViramelisIV
#print axioms ViramelisIV.joint_ancient_product_hasFDerivAt
