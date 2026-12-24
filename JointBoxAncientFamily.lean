module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JointAncientFamilyGeneric
public import JointContractingBox
public import RegularBoxGlobal

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem joint_parameter_box_lipschitz (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (ρ ε a b : ℝ)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 F z) :
    ∃ K : NNReal,LipschitzOnWith K F (jointParameterBox p0 ρ ε a b) := by
  let S:=jointParameterBox p0 ρ ε a b
  have hc : IsCompact S := (isCompact_closedBall p0 ρ).prod (isCompact_Icc.prod isCompact_Icc)
  have hcv : Convex ℝ S := (convex_closedBall p0 ρ).prod ((convex_Icc 0 ε).prod (convex_Icc a b))
  have hd : ContDiffOn ℝ 1 F S := fun z hz=>(hCD z hz).contDiffWithinAt
  exact hd.exists_lipschitzOnWith (by decide) hcv hc

theorem joint_box_ancient_family (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (ρ ε a b β y0 : ℝ)
    (hε : 0<ε) (hab : a<b) (hβ : 0<β) (hy0 : y0∈Ioo a b)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 F z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY F z.1 z.2.1 z.2.2≤ -β)
    (hwall : ∀ p∈Metric.closedBall p0 ρ,∀ u∈Icc 0 ε,0<F (p,u,a) ∧ F (p,u,b)<0) :
    ∃ Y : ShootingFullParams→ℝ→ℝ,∃ L≥0,
      (∀ p∈Metric.closedBall p0 ρ,(∀ t≤0,Y p t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t) ∧
      (∀ p∈Metric.closedBall p0 ρ,∀ q∈Metric.closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q) := by
  let P:=Metric.closedBall p0 ρ
  let G:=fun p t y=>F (p,ε*Real.exp (min t 0),clampReal a b y)
  have hu (t : ℝ) : ε*Real.exp (min t 0)∈Icc 0 ε := by
    have hh := Real.exp_le_exp.mpr (min_le_right t 0)
    rw [Real.exp_zero] at hh
    exact ⟨mul_nonneg hε.le (Real.exp_pos _).le,by nlinarith [mul_le_mul_of_nonneg_left hh hε.le]⟩
  have hwall' : ∀ p∈P,∀ t≤0,0<G p t a ∧ G p t b<0 := by
    intro p hp t _
    unfold G
    rw [clampReal_eq a b a ⟨le_rfl,hab.le⟩,clampReal_eq a b b ⟨hab.le,le_rfl⟩]
    exact hwall p hp _ (hu t)
  have hcon := joint_box_contraction F p0 ρ ε a b β hCD hD
  have hcon' : ∀ p∈P,∀ t≤0,∀ y∈Icc a b,∀ z∈Icc a b,(y-z)*(G p t y-G p t z)≤ -β*(y-z)^2 := by
    intro p hp t _ y hy z hz
    unfold G
    rw [clampReal_eq a b y hy,clampReal_eq a b z hz]
    exact hcon p hp _ (hu t) y hy z hz
  obtain ⟨K,hK⟩:=joint_parameter_box_lipschitz F p0 ρ ε a b hCD
  have hclose : ∀ p∈P,∀ q∈P,∀ t<0,∀ y∈Icc a b,|G p t y-G q t y|≤(K:ℝ)*dist p q := by
    intro p hp q hq t _ y hy
    unfold G
    rw [clampReal_eq a b y hy]
    have hh := hK.dist_le_mul _ (show (p,ε*Real.exp (min t 0),y)∈jointParameterBox p0 ρ ε a b from ⟨hp,hu t,hy⟩)
      _ (show (q,ε*Real.exp (min t 0),y)∈jointParameterBox p0 ρ ε a b from ⟨hq,hu t,hy⟩)
    rw [Real.dist_eq] at hh
    change _≤(K:ℝ)*max (dist p q) (max (dist (ε*Real.exp (min t 0)) (ε*Real.exp (min t 0))) (dist y y)) at hh
    simpa only [dist_self,max_self,max_eq_left dist_nonneg] using hh
  have hGlobal : ∀ p∈P,∃ K : ℝ≥0,(∀ t,LipschitzWith K (G p t)) ∧ ∀ s q,∃ z : ℝ→ℝ,z s=q ∧ ∀ t,HasDerivAt z (G p t (z t)) t := by
    intro p hp
    apply regular_box_global_scalar (fun u y=>F (p,u,y)) ε a b hab.le hε
    intro z hz
    have hu' : ε*z.1∈Icc 0 ε := ⟨mul_nonneg hε.le hz.1.1,by nlinarith [mul_le_mul_of_nonneg_left hz.1.2 hε.le]⟩
    have hCD' := hCD (p,ε*z.1,z.2) ⟨hp,hu',hz.2⟩
    have hJ : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>(p,ε*z.1,z.2)) z := by fun_prop
    have hG' := hCD'.comp z hJ
    have hG : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>F (p,ε*z.1,z.2)) z := hG'
    exact ((contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ×ℝ=>(1:ℝ)) z).prodMk hG).contDiffWithinAt
  obtain ⟨Y,hY,hYL⟩ := joint_ancient_parameter_family_exists G P 0 a b β y0 (K:ℝ) hab hβ hy0 K.coe_nonneg hwall' hcon' hclose
    (fun p hp=>by obtain ⟨K,hK,_⟩ := hGlobal p hp; exact ⟨K,hK⟩) (fun p hp=>by obtain ⟨_,_,hh⟩ := hGlobal p hp; exact hh)
  refine ⟨Y,(K:ℝ)/β,div_nonneg K.coe_nonneg hβ.le,?_,hYL⟩
  intro p hp
  refine ⟨(hY p hp).1,?_⟩
  intro t ht
  have hh:=(hY p hp).2 t ht
  unfold G at hh
  rw [min_eq_left ht.le,clampReal_eq a b (Y p t) ((hY p hp).1 t ht.le)] at hh
  exact hh

end
end ViramelisIV
#print axioms ViramelisIV.joint_parameter_box_lipschitz
#print axioms ViramelisIV.joint_box_ancient_family
