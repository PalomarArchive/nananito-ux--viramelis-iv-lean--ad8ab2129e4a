module
public import JointLinePartials

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_ancient_directional_variation (F : ShootingFullParams×ℝ×ℝ→ℝ) (p0 h : ShootingFullParams) (Y : ShootingFullParams→ℝ→ℝ) (ρ ε a b β L : ℝ)
    (hρ : 0<ρ) (hε : 0<ε) (hβ : 0<β) (hL : 0≤L)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 F z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY F z.1 z.2.1 z.2.2≤ -β)
    (hY : ∀ p∈Metric.closedBall p0 ρ,(∀ t≤0,Y p t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p∈Metric.closedBall p0 ρ,∀ q∈Metric.closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q) :
    ∃ V : ℝ→ℝ,∃ B≥0,(∀ t<0,|V t|≤B) ∧
      (∀ t<0,HasDerivAt (fun z:ℝ=>Y (p0+z • h) t) (V t) 0) ∧
      ∀ t<0,HasDerivAt V
        (jointPartialY F p0 (ε*Real.exp t) (Y p0 t)*V t+(fderiv ℝ F (p0,ε*Real.exp t,Y p0 t)) (h,0,0)) t := by
  let r:=ρ/(‖h‖+1)
  have hr : 0<r := div_pos hρ (by positivity)
  have hP (z : ℝ) (hz : z∈Icc (-r) r) : p0+z • h∈Metric.closedBall p0 ρ := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_right (abs_le.mpr hz) (norm_nonneg h)
    have h2 : r*(‖h‖+1)=ρ := by unfold r; field_simp
    linarith
  let G:=jointLineField F p0 h
  let Z:=fun z : ℝ=>Y (p0+z • h)
  have hC : ∀ z∈regularParameterBox r ε a b,ContDiffAt ℝ 1 G z := by
    intro z hz
    have hh : ContDiffAt ℝ 1 (fun w:ℝ×ℝ×ℝ=>(p0+w.1 • h,w.2.1,w.2.2)) z := by fun_prop
    have hhCD : ContDiffAt ℝ 1 F (p0+z.1 • h,z.2.1,z.2.2) := hCD (p0+z.1 • h,z.2.1,z.2.2) ⟨hP z.1 hz.1,hz.2.1,hz.2.2⟩
    exact hhCD.comp z hh
  have hD' : ∀ z∈regularParameterBox r ε a b,partialY G z.1 z.2.1 z.2.2≤ -β := by
    intro z hz
    have hmem : (p0+z.1 • h,z.2.1,z.2.2)∈jointParameterBox p0 ρ ε a b := ⟨hP z.1 hz.1,hz.2.1,hz.2.2⟩
    rw [joint_line_partial_height F p0 h z.1 z.2.1 z.2.2 (hCD (p0+z.1 • h,z.2.1,z.2.2) hmem)]
    exact hD (p0+z.1 • h,z.2.1,z.2.2) hmem
  have hZ : ∀ z∈Icc (-r) r,(∀ t≤0,Z z t∈Icc a b) ∧ ∀ t<0,HasDerivAt (Z z) (G (z,ε*Real.exp t,Z z t)) t := by
    intro z hz
    exact hY (p0+z • h) (hP z hz)
  have hLip' : ∀ z∈Icc (-r) r,∀ w∈Icc (-r) r,∀ t<0,|Z z t-Z w t|≤(L*‖h‖)*|z-w| := by
    intro z hz w hw t ht
    have hh := hLip (p0+z • h) (hP z hz) (p0+w • h) (hP w hw) t ht
    unfold Z
    rw [dist_eq_norm,show p0+z • h-(p0+w • h)=(z-w) • h by module,norm_smul,Real.norm_eq_abs] at hh
    nlinarith only [hh]
  obtain ⟨V,B,hB,hVB,hVp,hVd⟩:=triple_ancient_derivative G Z r ε a b β (L*‖h‖) hr hε hβ (mul_nonneg hL (norm_nonneg _)) hC hD' hZ hLip'
  have hzero : p0+(0:ℝ) • h=p0 := by simp
  have hZ0 (t : ℝ) : Z 0 t=Y p0 t := by simp [Z]
  refine ⟨V,B,hB,hVB,hVp,?_⟩
  intro t ht
  have hP0 : p0∈Metric.closedBall p0 ρ := Metric.mem_closedBall_self hρ.le
  have hu : ε*Real.exp t∈Icc 0 ε := ⟨mul_nonneg hε.le (Real.exp_pos _).le,by have hh:=Real.exp_le_one_iff.mpr ht.le; nlinarith⟩
  have hmem : (p0+(0:ℝ) • h,ε*Real.exp t,Y p0 t)∈jointParameterBox p0 ρ ε a b := by
    rw [hzero]
    exact ⟨hP0,hu,(hY p0 hP0).1 t ht.le⟩
  have hYeq := joint_line_partial_height F p0 h 0 (ε*Real.exp t) (Y p0 t) (hCD (p0+(0:ℝ) • h,ε*Real.exp t,Y p0 t) hmem)
  have hPeq := joint_line_partial_parameter F p0 h 0 (ε*Real.exp t) (Y p0 t) (hCD (p0+(0:ℝ) • h,ε*Real.exp t,Y p0 t) hmem)
  rw [hzero] at hYeq hPeq
  have hh:=hVd t ht
  rw [hZ0,hYeq,hPeq] at hh
  exact hh

end
end ViramelisIV
#print axioms ViramelisIV.joint_ancient_directional_variation
