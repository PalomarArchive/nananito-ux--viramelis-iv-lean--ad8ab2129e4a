module
public import JointKCLine

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_closedBall_line_restrict (p h : ShootingFullParams) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ r : ℝ,0<r ∧ ∀ z∈Icc (-r) r,p+z • h∈closedBall p ρ := by
  let r:=ρ/(‖h‖+1)
  have hr : 0<r := div_pos hρ (by positivity)
  refine ⟨r,hr,?_⟩
  intro z hz
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right (abs_le.mpr hz) (norm_nonneg h)
  have h2 : r*(‖h‖+1)=ρ := by unfold r; field_simp
  linarith

theorem joint_kc_saddle_variations (q c η k κ χ ρ ε a0 b0 β L : ℝ)
    (Y : ShootingFullParams→ℝ→ℝ)
    (hρ : 0<ρ) (hε : 0<ε) (hβ : 0<β) (hL : 0≤L)
    (hCD : ∀ z∈jointParameterBox (q,c,η,k) ρ ε a0 b0,ContDiffAt ℝ 1 jointSaddleField z)
    (hD : ∀ z∈jointParameterBox (q,c,η,k) ρ ε a0 b0,jointPartialY jointSaddleField z.1 z.2.1 z.2.2≤ -β)
    (hY : ∀ p∈closedBall ((q,c,η,k):ShootingFullParams) ρ,(∀ t≤0,Y p t∈Icc a0 b0) ∧
        ∀ t<0,HasDerivAt (Y p) (jointSaddleField (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p∈closedBall ((q,c,η,k):ShootingFullParams) ρ,∀ v∈closedBall ((q,c,η,k):ShootingFullParams) ρ,∀ t<0,
      |Y p t-Y v t|≤L*dist p v) :
    let F:=saddleFamilyField (leftThreshold q) (center q) (height q) c k η κ χ
    let Z:=fun p=>Y (fullKCLine q c η k κ χ p)
    ∃ R : ℝ,0<R ∧ ∃ K : ℝ,0≤K ∧ ∃ V : ℝ→ℝ,∃ B≥0,
      (∀ z∈regularParameterBox R ε a0 b0,ContDiffAt ℝ 1 F z) ∧
      (∀ p∈Icc (-R) R,(∀ t≤0,Z p t∈Icc a0 b0) ∧ ∀ t<0,HasDerivAt (Z p) (F (p,ε*Real.exp t,Z p t)) t) ∧
      (∀ p∈Icc (-R) R,∀ w∈Icc (-R) R,∀ t<0,|Z p t-Z w t|≤K*|p-w|) ∧
      (∀ t<0,|V t|≤B) ∧
      (∀ t<0,HasDerivAt (fun p=>Z p t) (V t) 0) ∧
      ∀ t<0,HasDerivAt V (partialY F 0 (ε*Real.exp t) (Z 0 t)*V t+partialP F 0 (ε*Real.exp t) (Z 0 t)) t := by
  dsimp only
  let p0:ShootingFullParams:=(q,c,η,k)
  let d:=fullKCDirection κ χ
  let F:=saddleFamilyField (leftThreshold q) (center q) (height q) c k η κ χ
  let Z:=fun p=>Y (fullKCLine q c η k κ χ p)
  obtain ⟨r,hr,hP0⟩:=joint_closedBall_line_restrict p0 d ρ hρ
  have hP (z : ℝ) (hz : z∈Icc (-r) r) : fullKCLine q c η k κ χ z∈closedBall p0 ρ := by
    rw [fullKCLine_eq]
    exact hP0 z hz
  have hF : jointLineField jointSaddleField p0 d=F := full_saddle_line_eq q c η k κ χ
  have hC : ∀ z∈regularParameterBox r ε a0 b0,ContDiffAt ℝ 1 F z := by
    intro z hz
    have hh : ContDiffAt ℝ 1 (fun w:ℝ×ℝ×ℝ=>(p0+w.1 • d,w.2.1,w.2.2)) z := by fun_prop
    have hCD' : ContDiffAt ℝ 1 jointSaddleField (p0+z.1 • d,z.2.1,z.2.2) :=
      hCD (p0+z.1 • d,z.2.1,z.2.2) ⟨hP0 z.1 hz.1,hz.2.1,hz.2.2⟩
    rw [←hF]
    exact hCD'.comp z hh
  have hD' : ∀ z∈regularParameterBox r ε a0 b0,partialY F z.1 z.2.1 z.2.2≤ -β := by
    intro z hz
    have hmem : (p0+z.1 • d,z.2.1,z.2.2)∈jointParameterBox p0 ρ ε a0 b0 := ⟨hP0 z.1 hz.1,hz.2.1,hz.2.2⟩
    rw [←hF,joint_line_partial_height jointSaddleField p0 d z.1 z.2.1 z.2.2 (hCD (p0+z.1 • d,z.2.1,z.2.2) hmem)]
    exact hD (p0+z.1 • d,z.2.1,z.2.2) hmem
  have hZ : ∀ p∈Icc (-r) r,(∀ t≤0,Z p t∈Icc a0 b0) ∧ ∀ t<0,HasDerivAt (Z p) (F (p,ε*Real.exp t,Z p t)) t := by
    intro p hp
    have hh:=hY (fullKCLine q c η k κ χ p) (hP p hp)
    refine ⟨hh.1,?_⟩
    intro t ht
    rw [←hF]
    change HasDerivAt (Z p) (jointSaddleField (p0+p • d,ε*Real.exp t,Z p t)) t
    rw [←fullKCLine_eq]
    exact hh.2 t ht
  have hL' : ∀ p∈Icc (-r) r,∀ w∈Icc (-r) r,∀ t<0,|Z p t-Z w t|≤(L*‖d‖)*|p-w| := by
    intro p hp w hw t ht
    have hh:=hLip (fullKCLine q c η k κ χ p) (hP p hp) (fullKCLine q c η k κ χ w) (hP w hw) t ht
    unfold Z
    rw [fullKCLine_eq,fullKCLine_eq,dist_eq_norm,show p0+p • d-(p0+w • d)=(p-w) • d by module,norm_smul,Real.norm_eq_abs] at hh
    rw [fullKCLine_eq,fullKCLine_eq]
    nlinarith only [hh]
  obtain ⟨V,B,hB,hVB,hVp,hVd⟩:=triple_ancient_derivative F Z r ε a0 b0 β (L*‖d‖) hr hε hβ (mul_nonneg hL (norm_nonneg _)) hC hD' hZ hL'
  exact ⟨r,hr,L*‖d‖,mul_nonneg hL (norm_nonneg _),V,B,hB,hC,hZ,hL',hVB,hVp,hVd⟩

end
end ViramelisIV
#print axioms ViramelisIV.joint_closedBall_line_restrict
#print axioms ViramelisIV.joint_kc_saddle_variations
