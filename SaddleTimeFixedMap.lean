module
public import SaddleCMJointSmooth
public import JointAncientCompactAtFamily

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def saddleUnitCoord : C(SmoothUnitInterval,ℝ) := ⟨fun v=>v.val,continuous_subtype_val⟩
def saddleTimeU (ε T : ℝ) : C(SmoothUnitInterval,ℝ) := (ε*Real.exp T) • saddleUnitCoord

theorem saddle_time_u_eval (ε T : ℝ) (v:SmoothUnitInterval) : saddleTimeU ε T v=ε*Real.exp T*v.val := rfl

theorem saddle_time_u_mem (ε T : ℝ) (hε : 0<ε) (hT : T<0) (v:SmoothUnitInterval) :
    saddleTimeU ε T v∈Icc 0 ε := by
  rw [saddle_time_u_eval]
  have he := Real.exp_le_one_iff.mpr hT.le
  refine ⟨mul_nonneg (mul_nonneg hε.le (Real.exp_pos _).le) v.2.1,?_⟩
  calc
    _ ≤ ε*Real.exp T*1 := mul_le_mul_of_nonneg_left v.2.2 (mul_nonneg hε.le (Real.exp_pos _).le)
    _ ≤ ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hε.le

def saddleTimeFixedMap (n:ℕ) (ε:ℝ) (z : AncientPT×C(SmoothUnitInterval,ℝ)) : C(SmoothUnitInterval,ℝ) :=
  saddleSmoothFixedMap n (saddleTimeU ε z.1.2) (z.1.1,z.2)

theorem saddle_time_fixed_map_smooth (n:ℕ) (ε:ℝ) (z : AncientPT×C(SmoothUnitInterval,ℝ))
    (hk : z.1.1.2.2.2≠1) (hb : center z.1.1.1≠0)
    (hsec : ∀ t,saddleCMSecDen (saddleTimeU ε z.1.2) (physicalSaddleCoeffs z.1.1,z.2) t≠0)
    (hg : ∀ t,saddleCMGDen (saddleTimeU ε z.1.2) (physicalSaddleCoeffs z.1.1,z.2) t≠0)
    (hfull : ∀ t,saddleCMFullDen (saddleTimeU ε z.1.2) (physicalSaddleCoeffs z.1.1,z.2) t≠0) :
    ContDiffAt ℝ (⊤:ℕ∞) (saddleTimeFixedMap n ε) z := by
  have hU : ContDiffAt ℝ (⊤:ℕ∞) (fun w:AncientPT×C(SmoothUnitInterval,ℝ)=>saddleTimeU ε w.1.2) z := by
    unfold saddleTimeU
    fun_prop
  have hp : ContDiffAt ℝ (⊤:ℕ∞) (fun w:AncientPT×C(SmoothUnitInterval,ℝ)=>w.1.1) z := by fun_prop
  have hY : ContDiffAt ℝ (⊤:ℕ∞) (fun w:AncientPT×C(SmoothUnitInterval,ℝ)=>w.2) z := by fun_prop
  have hF := (physical_saddle_cm_joint_smooth (saddleTimeU ε z.1.2) (z.1.1,z.2) hk hb hsec hg hfull).comp z (hU.prodMk (hp.prodMk hY))
  exact ((weightedUnitIntegralCLM n).contDiff.contDiffAt).comp z (hF.add (hY.const_smul ((n:ℝ)+1)))

end
end ViramelisIV
#print axioms ViramelisIV.saddle_time_u_eval
#print axioms ViramelisIV.saddle_time_u_mem
#print axioms ViramelisIV.saddle_time_fixed_map_smooth
