module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import AncientEquilibriumLimit
public import JointContractingBox

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem joint_ancient_equilibrium_family
    (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 : ShootingFullParams) (Y : ShootingFullParams→ℝ→ℝ)
    (ρ ε a b β : ℝ) (hε : 0<ε) (hab : a<b) (hβ : 0<β)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 F z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY F z.1 z.2.1 z.2.2≤ -β)
    (hwall : ∀ p∈closedBall p0 ρ,∀ u∈Icc 0 ε,0<F (p,u,a) ∧ F (p,u,b)<0)
    (hY : ∀ p∈closedBall p0 ρ,(∀ t≤0,Y p t∈Icc a b) ∧
      ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t) :
    ∃ Z:ShootingFullParams→ℝ,∀ p∈closedBall p0 ρ,
      Z p∈Ioo a b ∧ F (p,0,Z p)=0 ∧ Tendsto (Y p) atBot (𝓝 (Z p)) := by
  have hroot : ∀ p:ShootingFullParams,∃ z, p∈closedBall p0 ρ → z∈Ioo a b ∧ F (p,0,z)=0 := by
    intro p
    by_cases hp : p∈closedBall p0 ρ
    · have h0 : (0:ℝ)∈Icc 0 ε := ⟨le_rfl,hε.le⟩
      have hw:=hwall p hp 0 h0
      have hC : ContinuousOn (fun y=>F (p,0,y)) (Icc a b) := by
        intro y hy
        exact (joint_height_derivative F p 0 y (hCD (p,0,y) ⟨hp,h0,hy⟩)).continuousAt.continuousWithinAt
      obtain ⟨z,hz,hF⟩:=intermediate_value_Icc' hab.le hC (show (0:ℝ)∈Icc (F (p,0,b)) (F (p,0,a)) from ⟨hw.2.le,hw.1.le⟩)
      have hz0 : a<z := lt_of_le_of_ne hz.1 (by intro h; rw [←h] at hF; linarith [hw.1])
      have hz1 : z<b := lt_of_le_of_ne hz.2 (by intro h; rw [h] at hF; linarith [hw.2])
      exact ⟨z,fun _=>⟨⟨hz0,hz1⟩,hF⟩⟩
    · exact ⟨0,fun h=>(hp h).elim⟩
  choose Z hZ using hroot
  refine ⟨Z,?_⟩
  intro p hp
  have hz:=hZ p hp
  refine ⟨hz.1,hz.2,?_⟩
  have hzC := (hCD (p,0,Z p) ⟨hp,⟨le_rfl,hε.le⟩,Ioo_subset_Icc_self hz.1⟩).continuousAt
  have harg : Tendsto (fun t:ℝ=>(p,ε*Real.exp t,Z p)) atBot (𝓝 (p,0,Z p)) := by
    have hh := Real.tendsto_exp_atBot.const_mul ε
    rw [mul_zero] at hh
    exact tendsto_const_nhds.prodMk_nhds (hh.prodMk_nhds tendsto_const_nhds)
  have hlim:=hzC.tendsto.comp harg
  rw [hz.2] at hlim
  have hcon := joint_box_contraction F p0 ρ ε a b β hCD hD
  have hu (t : ℝ) (ht : t<0) : ε*Real.exp t∈Icc 0 ε :=
    ⟨mul_nonneg hε.le (Real.exp_pos _).le,by nlinarith [Real.exp_le_one_iff.mpr ht.le]⟩
  exact ancient_equilibrium_limit (fun t y=>F (p,ε*Real.exp t,y)) (Y p) 0 a b β (Z p)
    hab hβ (Ioo_subset_Icc_self hz.1) (fun t ht=>(hY p hp).1 t ht.le) (hY p hp).2
    (fun t ht=>hcon p hp _ (hu t ht)) hlim

end
end ViramelisIV
#print axioms ViramelisIV.joint_ancient_equilibrium_family
