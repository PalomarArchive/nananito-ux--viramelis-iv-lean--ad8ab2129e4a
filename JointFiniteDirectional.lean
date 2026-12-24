module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import FiniteFamilyVariationCont
public import JointSaddleC1Family

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

def jointFiniteLineField (F : ShootingFullParams×(ℝ×ℝ)→(ℝ×ℝ)) (p h : ShootingFullParams) (z : ℝ×(ℝ×ℝ)) : ℝ×ℝ :=
  F (p+z.1 • h,z.2)

theorem joint_finite_directional_variation (F : ShootingFullParams×(ℝ×ℝ)→(ℝ×ℝ)) (p h : ShootingFullParams)
    (Y : ShootingFullParams→ℝ→(ℝ×ℝ)) (S : Set (ℝ×ℝ)) (ρ T L : ℝ) (v0 : ℝ×ℝ)
    (hS : IsCompact S) (hcv : Convex ℝ S) (hρ : 0<ρ) (hT : 0<T) (hL : 0≤L)
    (hCD : ∀ z∈closedBall p ρ ×ˢ S,ContDiffAt ℝ 1 F z)
    (hY : ∀ q∈closedBall p ρ,∀ t∈Icc 0 T,Y q t∈S ∧ HasDerivAt (Y q) (F (q,Y q t)) t)
    (hLip : ∀ q∈closedBall p ρ,∀ t∈Icc 0 T,‖Y q t-Y p t‖≤L*dist q p)
    (h0 : HasDerivAt (fun z:ℝ=>Y (p+z • h) 0) v0 0) :
    ∃ V : ℝ→(ℝ×ℝ),V 0=v0 ∧ ContinuousOn V (Icc 0 T) ∧
      (∀ t∈Icc 0 T,HasDerivAt (fun z:ℝ=>Y (p+z • h) t) (V t) 0) ∧
      ∀ t∈Ioo 0 T,HasDerivAt V ((fderiv ℝ F (p,Y p t)) (h,V t)) t := by
  let r:=ρ/(‖h‖+1)
  have hr : 0<r := div_pos hρ (by positivity)
  have hP (z : ℝ) (hz : z∈Icc (-r) r) : p+z • h∈closedBall p ρ := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_right (abs_le.mpr hz) (norm_nonneg h)
    have h2 : r*(‖h‖+1)=ρ := by unfold r; field_simp
    linarith
  let G:=jointFiniteLineField F p h
  let Z:=fun z : ℝ=>Y (p+z • h)
  let C:=Icc (-r) r ×ˢ S
  have hc : IsCompact C := isCompact_Icc.prod hS
  have hcv' : Convex ℝ C := (convex_Icc _ _).prod hcv
  have hG : ∀ z∈C,ContDiffAt ℝ 1 G z := by
    intro z hz
    have hh : ContDiffAt ℝ 1 (fun w:ℝ×(ℝ×ℝ)=>(p+w.1 • h,w.2)) z := by fun_prop
    have hCD' : ContDiffAt ℝ 1 F (p+z.1 • h,z.2) := hCD (p+z.1 • h,z.2) ⟨hP z.1 hz.1,hz.2⟩
    exact hCD'.comp z hh
  have hZ : ∀ z,|z|<r → ∀ t∈Icc 0 T,(z,Z z t)∈C ∧ HasDerivAt (Z z) (G (z,Z z t)) t := by
    intro z hz t ht
    have hz' : z∈Icc (-r) r := abs_le.mp hz.le
    have hh := hY (p+z • h) (hP z hz') t ht
    exact ⟨⟨hz',hh.1⟩,hh.2⟩
  have hLip' : ∀ z,|z|<r → ∀ t∈Icc 0 T,‖Z z t-Z 0 t‖≤(L*‖h‖)*|z| := by
    intro z hz t ht
    have hh:=hLip (p+z • h) (hP z (abs_le.mp hz.le)) t ht
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hh
    have he : Z 0 t=Y p t := by simp [Z]
    rw [he]
    exact (show ‖Z z t-Y p t‖≤L*(|z| * ‖h‖) from hh).trans (by ring_nf; exact le_rfl)
  obtain ⟨V,hV0,hVc,hVp,hVd⟩:=finite_parameter_family_variation_continuous G Z C r T (L*‖h‖) v0 hc hcv' hG hr hT (mul_nonneg hL (norm_nonneg _)) hZ hLip' h0
  refine ⟨V,hV0,hVc,hVp,?_⟩
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have hP0 : p∈closedBall p ρ := mem_closedBall_self hρ.le
  have hCD' : ContDiffAt ℝ 1 F (p,Y p t) := hCD (p,Y p t) ⟨hP0,(hY p hP0 t ht').1⟩
  have hzero : p+(0:ℝ) • h=p := by simp
  have hZ0 : Z 0 t=Y p t := by simp [Z]
  have hGCD : ContDiffAt ℝ 1 G (0,Z 0 t) := hG _ ⟨by simp [hr.le],by rw [hZ0]; exact (hY p hP0 t ht').1⟩
  have hline : HasDerivAt (fun w:ℝ=>((w,Z 0 t+w • V t):ℝ×(ℝ×ℝ))) (1,V t) 0 := by
    have hh : HasDerivAt (fun w:ℝ=>Z 0 t+w • V t) (V t) 0 := by
      convert ((hasDerivAt_id (0:ℝ)).smul_const (V t)).const_add (Z 0 t) using 1 <;> simp [id_eq]
    exact (hasDerivAt_id (0:ℝ)).prodMk hh
  have hline' : HasDerivAt (fun w:ℝ=>((p+w • h,Y p t+w • V t):ShootingFullParams×(ℝ×ℝ))) (h,V t) 0 := by
    have hh : HasDerivAt (fun w:ℝ=>p+w • h) h 0 := by
      convert ((hasDerivAt_id (0:ℝ)).smul_const h).const_add p using 1 <;> simp [id_eq]
    have hv : HasDerivAt (fun w:ℝ=>Y p t+w • V t) (V t) 0 := by
      convert ((hasDerivAt_id (0:ℝ)).smul_const (V t)).const_add (Y p t) using 1 <;> simp [id_eq]
    exact hh.prodMk hv
  have hf1 : HasFDerivAt G (fderiv ℝ G (0,Z 0 t)) ((0:ℝ),Z 0 t+(0:ℝ) • V t) := by
    simpa only [zero_smul,add_zero] using (hGCD.differentiableAt (by norm_num)).hasFDerivAt
  have hf2 : HasFDerivAt F (fderiv ℝ F (p,Y p t)) (p+(0:ℝ) • h,Y p t+(0:ℝ) • V t) := by
    simpa only [zero_smul,add_zero] using (hCD'.differentiableAt (by norm_num)).hasFDerivAt
  have hd1 := hf1.comp_hasDerivAt 0 hline
  have hd2 := hf2.comp_hasDerivAt 0 hline'
  have heq : (fderiv ℝ G (0,Z 0 t)) (1,V t)=(fderiv ℝ F (p,Y p t)) (h,V t) := by
    have he : (G ∘ fun w:ℝ=>(w,Z 0 t+w • V t))=(F ∘ fun w:ℝ=>(p+w • h,Y p t+w • V t)) := by
      funext w
      simp only [Function.comp_apply,G,jointFiniteLineField,hZ0]
    rw [he] at hd1
    exact hd1.unique hd2
  rw [←heq]
  exact hVd t ht

end
end ViramelisIV
#print axioms ViramelisIV.joint_finite_directional_variation
