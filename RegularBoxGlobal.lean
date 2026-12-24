module
public import ScalarNonautonomousGlobal
public import ClampedODE

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem exp_clipped_lipschitz : LipschitzWith 1 (fun t:ℝ=>Real.exp (min t 0)) := by
  apply LipschitzWith.of_dist_le_mul
  intro t u
  have hmin : |min t 0-min u 0|≤|t-u| := by
    rcases le_total t 0 with ht|ht <;> rcases le_total u 0 with hu|hu
    · rw [min_eq_left ht,min_eq_left hu]
    · rw [min_eq_left ht,min_eq_right hu,sub_zero,abs_of_nonpos ht,abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right ht,min_eq_left hu,zero_sub,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right ht,min_eq_right hu,sub_self,abs_zero]; exact abs_nonneg _
  let a:=min t 0
  let b:=min u 0
  have ha : a≤0 := min_le_right _ _
  have hb : b≤0 := min_le_right _ _
  have hExp : |Real.exp a-Real.exp b|≤|a-b| := by
    rcases lt_trichotomy a b with h|h|h
    · have hh:=derivative_abs_endpoint Real.exp Real.exp a b 1 h Real.continuous_exp.continuousOn
        (fun z hz=>Real.hasDerivAt_exp z)
        (fun z hz=>by rw [abs_of_pos (Real.exp_pos _),←Real.exp_zero]; exact Real.exp_le_exp.mpr (le_trans hz.2.le hb))
      rw [abs_sub_comm,abs_of_nonpos (sub_nonpos.mpr h.le)]
      convert hh using 1; ring
    · rw [h,sub_self,sub_self,abs_zero]
    · have hh:=derivative_abs_endpoint Real.exp Real.exp b a 1 h Real.continuous_exp.continuousOn
        (fun z hz=>Real.hasDerivAt_exp z)
        (fun z hz=>by rw [abs_of_pos (Real.exp_pos _),←Real.exp_zero]; exact Real.exp_le_exp.mpr (le_trans hz.2.le ha))
      rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
      simpa only [one_mul] using hh
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hExp.trans hmin

theorem regular_box_global_scalar (G : ℝ→ℝ→ℝ) (ε a b : ℝ)
    (hab : a≤b) (_hε : 0<ε)
    (hCD : ContDiffOn ℝ 1 (fun z:ℝ×ℝ=>((1:ℝ),G (ε*z.1) z.2)) (Icc (0:ℝ) 1 ×ˢ Icc a b)) :
    ∃ K : ℝ≥0, (∀ t,LipschitzWith K (fun y=>G (ε*Real.exp (min t 0)) (clampReal a b y))) ∧
      ∀ s q,∃ y : ℝ→ℝ,y s=q ∧ ∀ t,HasDerivAt y (G (ε*Real.exp (min t 0)) (clampReal a b (y t))) t := by
  let V:=fun z:ℝ×ℝ=>((1:ℝ),G (ε*z.1) z.2)
  obtain ⟨K,L,hLip,hBound⟩ := clampRect_extension V a b hab hCD
  let J:=fun z:ℝ×ℝ=>(Real.exp (min z.1 0),z.2)
  have hJ : LipschitzWith 1 J := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    have hh := exp_clipped_lipschitz.dist_le_mul z.1 w.1
    rw [NNReal.coe_one,one_mul] at hh
    unfold J
    rw [Prod.dist_eq,Prod.dist_eq,NNReal.coe_one,one_mul,max_le_iff]
    exact ⟨le_trans hh (le_max_left _ _),le_max_right _ _⟩
  let F:=fun t y=>G (ε*Real.exp (min t 0)) (clampReal a b y)
  have hF : (fun z:ℝ×ℝ=>((1:ℝ),F z.1 z.2))=V∘clampRect a b∘J := by
    funext z
    have hExp : Real.exp (min z.1 0)∈Icc 0 1 := ⟨(Real.exp_pos _).le,by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (min_le_right _ _)⟩
    unfold F V clampRect J
    simp only [Function.comp_apply,clampReal_eq 0 1 _ hExp]
  have hLipF : LipschitzWith K (fun z:ℝ×ℝ=>((1:ℝ),F z.1 z.2)) := by
    rw [hF]
    simpa only [mul_one,Function.comp_assoc] using hLip.comp hJ
  have hBoundF : ∀ z:ℝ×ℝ,‖((1:ℝ),F z.1 z.2)‖≤(L:ℝ) := by
    intro z
    have hh:=hBound (J z)
    change ‖(V∘clampRect a b∘J) z‖≤(L:ℝ) at hh
    rw [←hF] at hh
    exact hh
  refine ⟨K,?_,scalar_nonautonomous_global_from_vector F K L hLipF hBoundF⟩
  intro t
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have hh:=hLipF.dist_le_mul (t,y) (t,z)
  simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using hh

end
end ViramelisIV
#print axioms ViramelisIV.exp_clipped_lipschitz
#print axioms ViramelisIV.regular_box_global_scalar
