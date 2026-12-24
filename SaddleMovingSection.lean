module
public import MovingTimeVariation
public import SaddleParameterVariation

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem uniform_parameter_joint_continuity (Y : ℝ→ℝ→ℝ) (ρ L t0 : ℝ)
    (hρ : 0<ρ) (hL : 0≤L) (ht0 : t0<0)
    (hY : ContinuousAt (Y 0) t0)
    (hLip : ∀ p,|p|<ρ → ∀ t<0,|Y p t-Y 0 t|≤L*|p|) :
    ContinuousAt (fun z:ℝ×ℝ=>Y z.1 z.2) (0,t0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨δ,hδ,hδB⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hY.tendsto (e/2) (by positivity))
  let r:=min δ (min ρ (min (-t0/2) (e/(2*(L+1)))))
  have hr : 0<r := lt_min hδ (lt_min hρ (lt_min (by linarith) (div_pos he (by linarith))))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r,hr,?_⟩
  intro z hz
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] at hz
  have hpρ : |z.1|<ρ := lt_of_lt_of_le hz.1 (le_trans (min_le_right _ _) (min_le_left _ _))
  have htD : |z.2-t0|<δ := lt_of_lt_of_le hz.2 (min_le_left _ _)
  have htneg : z.2<0 := by
    have hh := lt_of_lt_of_le hz.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    linarith [(abs_lt.mp hh).2]
  have hsmall : L*|z.1|<e/2 := by
    have hh := lt_of_lt_of_le hz.1 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hh' := (lt_div_iff₀ (show 0<2*(L+1) by linarith)).mp hh
    nlinarith [abs_nonneg z.1]
  have hold := hδB (y:=z.2) (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at hold ⊢
  have hh := abs_add_le (Y z.1 z.2-Y 0 z.2) (Y 0 z.2-Y 0 t0)
  rw [show Y z.1 z.2-Y 0 z.2+(Y 0 z.2-Y 0 t0)=Y z.1 z.2-Y 0 t0 by ring] at hh
  linarith [hLip z.1 hpρ z.2 htneg]

theorem saddle_local_moving_section_derivative (F : ℝ×ℝ×ℝ→ℝ) (Y : ℝ→ℝ→ℝ)
    (u n : ℝ→ℝ) (ε ρ L v un nn : ℝ)
    (hε : 0<ε) (hρ : 0<ρ) (hL : 0≤L)
    (hu : 0<u 0 ∧ u 0<ε)
    (hud : HasDerivAt u un 0) (hnd : HasDerivAt n nn 0)
    (hY : ∀ p,|p|<ρ → ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p,|p|<ρ → ∀ t<0,|Y p t-Y 0 t|≤L*|p|)
    (hF : ContinuousAt F (0,u 0,Y 0 (Real.log (u 0/ε))))
    (hV : HasDerivAt (fun p=>Y p (Real.log (u 0/ε))) v 0) :
    HasDerivAt (fun p=>n p-u p*Y p (Real.log (u p/ε)))
      (nn-un*(Y 0 (Real.log (u 0/ε))+F (0,u 0,Y 0 (Real.log (u 0/ε))))-u 0*v) 0 := by
  let t0:=Real.log (u 0/ε)
  let σ:=fun p=>Real.log (u p/ε)
  let D:=fun p t=>F (p,ε*Real.exp t,Y p t)
  have ht0 : t0<0 := Real.log_neg (div_pos hu.1 hε) ((div_lt_iff₀ hε).mpr (by simpa using hu.2))
  have hY0 : ContinuousAt (Y 0) t0 := (hY 0 (by simpa using hρ) t0 ht0).continuousAt
  have hjoint := uniform_parameter_joint_continuity Y ρ L t0 hρ hL ht0 hY0 hLip
  have heq : ε*Real.exp t0=u 0 := by unfold t0; rw [Real.exp_log (div_pos hu.1 hε),mul_div_cancel₀ _ hε.ne']
  have hD : ContinuousAt (fun z:ℝ×ℝ=>D z.1 z.2) (0,t0) := by
    have hZ : ContinuousAt (fun z:ℝ×ℝ=>(z.1,ε*Real.exp z.2,Y z.1 z.2)) (0,t0) :=
      continuousAt_fst.prodMk ((by fun_prop : Continuous (fun z:ℝ×ℝ=>ε*Real.exp z.2)).continuousAt.prodMk hjoint)
    have hF' : ContinuousAt F ((fun z:ℝ×ℝ=>(z.1,ε*Real.exp z.2,Y z.1 z.2)) (0,t0)) := by
      change ContinuousAt F (0,ε*Real.exp t0,Y 0 t0)
      rw [heq]
      exact hF
    exact ContinuousAt.comp (f:=fun z:ℝ×ℝ=>(z.1,ε*Real.exp z.2,Y z.1 z.2)) (g:=F) hF' hZ
  have hσ : HasDerivAt σ (un/(u 0)) 0 := by
    have hh := (hud.div_const ε).log (div_ne_zero hu.1.ne' hε.ne')
    convert hh using 1
    field_simp [hu.1.ne',hε.ne']
  have hmove := scalar_moving_time_variation Y D σ ρ t0 v (un/u 0) hρ ht0 hY hD rfl hσ hV
  have hh := hnd.sub (hud.mul hmove)
  convert hh using 1
  simp only [σ,D,heq,t0]
  field_simp [hu.1.ne']
  ring

end
end ViramelisIV
#print axioms ViramelisIV.uniform_parameter_joint_continuity
#print axioms ViramelisIV.saddle_local_moving_section_derivative
