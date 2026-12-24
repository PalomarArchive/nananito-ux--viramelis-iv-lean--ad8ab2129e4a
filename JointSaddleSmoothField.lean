module
public import SaddleParameterBox
public import JointCriticalContinuity

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

abbrev ShootingFullParams := ℝ×ℝ×ℝ×ℝ

def jointSaddleField (z : ShootingFullParams×ℝ×ℝ) : ℝ :=
  saddleRegularField (center z.1.1) (shootingN (leftThreshold z.1.1) z.1.2.2.2)
    (height z.1.1) z.1.2.1 z.1.2.2.2 z.1.2.2.1 z.2.1 z.2.2

theorem joint_saddle_field_smooth (z0 : ShootingFullParams×ℝ×ℝ)
    (hk : z0.1.2.2.2≠1) (hb : center z0.1.1≠0)
    (hn : shootingN (leftThreshold z0.1.1) z0.1.2.2.2≠center z0.1.1)
    (hm : let m:=shootingN (leftThreshold z0.1.1) z0.1.2.2.2-z0.2.1*z0.2.2
      m≠center z0.1.1 ∧ m≠0 ∧ m≠1)
    (hη : z0.1.2.2.1≠0)
    (hden : saddleDenominator (center z0.1.1) (shootingN (leftThreshold z0.1.1) z0.1.2.2.2)
      (height z0.1.1) z0.1.2.1 z0.1.2.2.1 z0.2.1 z0.2.2≠0) :
    ContDiffAt ℝ (⊤ : ℕ∞) jointSaddleField z0 := by
  let Q:=fun z : ShootingFullParams×ℝ×ℝ=>z.1.1
  let K:=fun z : ShootingFullParams×ℝ×ℝ=>z.1.2.2.2
  let C:=fun z : ShootingFullParams×ℝ×ℝ=>z.1.2.1
  let E:=fun z : ShootingFullParams×ℝ×ℝ=>z.1.2.2.1
  let b:=fun z=>center (Q z)
  let a:=fun z=>leftThreshold (Q z)
  let H:=fun z=>height (Q z)
  let N:=fun z=>shootingN (a z) (K z)
  let m:=fun z=>N z-z.2.1*z.2.2
  have hQ : ContDiffAt ℝ (⊤ : ℕ∞) Q z0 := by unfold Q; fun_prop
  have hK : ContDiffAt ℝ (⊤ : ℕ∞) K z0 := by unfold K; fun_prop
  have hC : ContDiffAt ℝ (⊤ : ℕ∞) C z0 := by unfold C; fun_prop
  have hE : ContDiffAt ℝ (⊤ : ℕ∞) E z0 := by unfold E; fun_prop
  have hB : ContDiffAt ℝ (⊤ : ℕ∞) b z0 := by unfold b center; fun_prop
  have hA : ContDiffAt ℝ (⊤ : ℕ∞) a z0 := by unfold a leftThreshold; fun_prop
  have hH : ContDiffAt ℝ (⊤ : ℕ∞) H z0 := by unfold H height; fun_prop
  have hNden : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>2*(1-K z)) z0 := by fun_prop
  have hN : ContDiffAt ℝ (⊤ : ℕ∞) N z0 := hA.div hNden (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hk.symm))
  have hmC : ContDiffAt ℝ (⊤ : ℕ∞) m z0 := by unfold m; fun_prop
  have hK0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>shootingK0 (b z)) z0 := by
    unfold shootingK0
    exact contDiffAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) hb)
  have hSDen : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>(b z-N z)*(b z-m z)) z0 := by fun_prop
  have hSDen0 : (b z0-N z0)*(b z0-m z0)≠0 := mul_ne_zero (sub_ne_zero.mpr hn.symm) (sub_ne_zero.mpr hm.1.symm)
  have hSNum : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>(shootingK0 (b z)-K z)*b z) z0 := by fun_prop
  have hS : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>shootingSecant (b z) (K z) (N z) (m z)) z0 := hSNum.div hSDen hSDen0
  have hGden : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>E z*M (m z)*(b z-m z)) z0 := by unfold M; fun_prop
  have hGden0 : E z0*M (m z0)*(b z0-m z0)≠0 := by
    unfold M
    exact mul_ne_zero (mul_ne_zero hη (mul_ne_zero hm.2.1 (sub_ne_zero.mpr hm.2.2.symm))) (sub_ne_zero.mpr hm.1.symm)
  have hgNum : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>activeF (b z) (H z) (C z) (m z)) z0 := by unfold activeF; fun_prop
  have hG : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>shootingG (b z) (H z) (C z) (E z) (m z)) z0 := hgNum.div hGden hGden0
  have hNum : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>1-shootingSecant (b z) (K z) (N z) (m z)*z.2.2) z0 := by fun_prop
  have hDen : ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>(1-z.2.1)*shootingG (b z) (H z) (C z) (E z) (m z)) z0 := by fun_prop
  exact (hNum.div hDen hden).sub (contDiffAt_snd.comp z0 contDiffAt_snd)

theorem joint_saddle_base_smooth (q c η k y : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hη : 0<η) (hk : k<1)
    (hn : 0<shootingN (leftThreshold q) k ∧ shootingN (leftThreshold q) k<center q)
    (hg : 0<shootingG (center q) (height q) c η (shootingN (leftThreshold q) k)) :
    ContDiffAt ℝ (⊤ : ℕ∞) jointSaddleField ((q,c,η,k),0,y) := by
  have hb : 0<center q ∧ center q<1 := by unfold center; constructor <;> linarith
  apply joint_saddle_field_smooth
  · exact hk.ne
  · exact hb.1.ne'
  · exact hn.2.ne
  · simp only [zero_mul,sub_zero]
    exact ⟨hn.2.ne,hn.1.ne',(lt_trans hn.2 hb.2).ne⟩
  · exact hη.ne'
  · unfold saddleDenominator
    simpa only [zero_mul,sub_zero,one_mul] using hg.ne'

end
end ViramelisIV
#print axioms ViramelisIV.joint_saddle_field_smooth
#print axioms ViramelisIV.joint_saddle_base_smooth
