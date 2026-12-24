module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JointKCSaddleVariations
public import JointFiniteDirectional

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_kc_finite_variations (q c η k κ χ ρ A N S L : ℝ)
    (Z : ShootingFullParams→ℝ→(ℝ×ℝ))
    (hb : 0<center q ∧ center q<1) (hη : 0<η) (hA : 0<A) (hNb : N<center q)
    (hρ : 0<ρ) (hS : 0<S) (hL : 0≤L)
    (hinit : ∀ p∈closedBall ((q,c,η,k):ShootingFullParams) ρ,Z p 0=jointFullShootingInitial p)
    (hphys : ∀ p∈closedBall ((q,c,η,k):ShootingFullParams) ρ,∀ t∈Icc 0 S,Z p t∈Ioo (0:ℝ) 1 ×ˢ Ioo A N ∧
        HasDerivAt (Z p) (jointFullShootingField (p,Z p t)) t)
    (hLip : ∀ p∈closedBall ((q,c,η,k):ShootingFullParams) ρ,∀ v∈closedBall ((q,c,η,k):ShootingFullParams) ρ,∀ t∈Icc 0 S,
      dist (Z p t) (Z v t)≤L*dist p v) :
    let G:=paramShooting (center q) (height q) c k η κ χ
    let W:=fun p=>Z (fullKCLine q c η k κ χ p)
    ∃ V : ℝ→(ℝ×ℝ),V 0=(-κ*shootingH (center q) (leftThreshold q),0) ∧ ContinuousOn V (Icc 0 S) ∧
      (∀ t∈Icc 0 S,HasDerivAt (fun p=>W p t) (V t) 0) ∧
      ∀ t∈Ioo 0 S,HasDerivAt V ((fderiv ℝ G (0,W 0 t)) (1,V t)) t := by
  dsimp only
  let p0:ShootingFullParams:=(q,c,η,k)
  let d:=fullKCDirection κ χ
  let G:=paramShooting (center q) (height q) c k η κ χ
  let W:=fun p=>Z (fullKCLine q c η k κ χ p)
  obtain ⟨r,hr,hP0⟩:=joint_closedBall_line_restrict p0 d ρ hρ
  have hP (z : ℝ) (hz : z∈Icc (-r) r) : fullKCLine q c η k κ χ z∈closedBall p0 ρ := by
    rw [fullKCLine_eq]
    exact hP0 z hz
  let C:= Icc (-r) r ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc A N)
  have hc : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcv : Convex ℝ C := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hCD : ∀ z∈C,ContDiffAt ℝ 1 G z := by
    intro z hz
    exact param_shooting_contDiffAt (center q) (height q) c k η κ χ z hb hη
      ⟨lt_of_lt_of_le hA hz.2.2.1,lt_of_le_of_lt hz.2.2.2 hNb⟩
  have hW : ∀ p,|p|<r → ∀ t∈Icc 0 S,(p,W p t)∈C ∧ HasDerivAt (W p) (G (p,W p t)) t := by
    intro p hp t ht
    have hh:=hphys (fullKCLine q c η k κ χ p) (hP p (Ioo_subset_Icc_self (abs_lt.mp hp))) t ht
    refine ⟨⟨Ioo_subset_Icc_self (abs_lt.mp hp),Ioo_subset_Icc_self hh.1.1,Ioo_subset_Icc_self hh.1.2⟩,?_⟩
    unfold G
    rw [←full_shooting_line_eq]
    change HasDerivAt (W p) (jointFullShootingField (p0+p • d,W p t)) t
    rw [←fullKCLine_eq]
    exact hh.2
  have hL' : ∀ p,|p|<r → ∀ t∈Icc 0 S,‖W p t-W 0 t‖≤(L*‖d‖)*|p| := by
    intro p hp t ht
    have hh:=hLip (fullKCLine q c η k κ χ p) (hP p (Ioo_subset_Icc_self (abs_lt.mp hp))) (fullKCLine q c η k κ χ 0) (hP 0 (by simp [hr.le])) t ht
    have he : dist (fullKCLine q c η k κ χ p) (fullKCLine q c η k κ χ 0)=|p| * ‖d‖ := by
      rw [fullKCLine_eq,fullKCLine_eq,zero_smul,add_zero,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    rw [he,dist_eq_norm] at hh
    nlinarith only [hh]
  have h0 : HasDerivAt (fun p=>W p 0) (-κ*shootingH (center q) (leftThreshold q),0) 0 := by
    have he : (fun p=>W p 0)=ᶠ[𝓝 (0:ℝ)] (fun p=>(shootingF (center q) k (leftThreshold q)+p*(-κ*shootingH (center q) (leftThreshold q)),leftThreshold q)) := by
      filter_upwards [Ioo_mem_nhds (show -r<(0:ℝ) by linarith) hr] with p hp
      change Z (fullKCLine q c η k κ χ p) 0=_
      rw [hinit _ (hP p (Ioo_subset_Icc_self hp))]
      unfold jointFullShootingInitial fullKCLine shootingF
      congr 1
      ring
    have hh := ((hasDerivAt_const (0:ℝ) (shootingF (center q) k (leftThreshold q))).add ((hasDerivAt_id (0:ℝ)).mul_const (-κ*shootingH (center q) (leftThreshold q)))).prodMk (hasDerivAt_const (0:ℝ) (leftThreshold q))
    exact (by simpa only [id,one_mul,zero_add,Pi.add_apply] using hh : HasDerivAt (fun p=>(shootingF (center q) k (leftThreshold q)+p*(-κ*shootingH (center q) (leftThreshold q)),leftThreshold q)) (-κ*shootingH (center q) (leftThreshold q),0) 0).congr_of_eventuallyEq he
  exact finite_parameter_family_variation_continuous G W C r S (L*‖d‖) (-κ*shootingH (center q) (leftThreshold q),0)
    hc hcv hCD hr hS (mul_nonneg hL (norm_nonneg _)) hW hL' h0

end
end ViramelisIV
#print axioms ViramelisIV.joint_kc_finite_variations
