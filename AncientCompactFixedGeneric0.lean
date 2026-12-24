module
public import AncientCompactification

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ancient_compact_fixed_generic
    (G : ℝ→ℝ→ℝ) (Y : ℝ→ℝ) (Z ε : ℝ) (n : ℕ)
    (W F : C(SmoothUnitInterval,ℝ))
    (hY : ∀ t<0,HasDerivAt Y (G (ε*Real.exp t) (Y t)) t)
    (hZ : G 0 Z=0)
    (hW : ∀ v:SmoothUnitInterval,W v=ancientCompactify Y Z v)
    (hF : ∀ v:SmoothUnitInterval,F v=G (ε*Real.exp (-1)*v.val) (W v)) :
    weightedUnitIntegralCLM n (F+((n:ℝ)+1) • W)=W := by
  let y:=ancientCompactify Y Z
  have hy (v:ℝ) (hv:v∈Icc (0:ℝ) 1) : W ⟨v,hv⟩=y v := hW ⟨v,hv⟩
  have hd (v:ℝ) (hv:v∈Ioo (0:ℝ) 1) : HasDerivAt y (F ⟨v,Ioo_subset_Icc_self hv⟩/v) v := by
    have ht : Real.log v-1<0 := by linarith [Real.log_neg hv.1 hv.2]
    have hh := ancient_compactify_derivative Y Z v _ hv.1 (hY (Real.log v-1) ht)
    have hscale : ε*Real.exp (Real.log v-1)=ε*Real.exp (-1)*v := by
      rw [show Real.log v-1=Real.log v+(-1) by ring,Real.exp_add,Real.exp_log hv.1]
      ring
    rw [hscale] at hh
    have hF' : F ⟨v,Ioo_subset_Icc_self hv⟩=G (ε*Real.exp (-1)*v) (Y (Real.log v-1)) := by
      rw [hF,hW]
      exact congrArg (fun z=>G (ε*Real.exp (-1)*v) z) (ite_eq_right (not_le_of_gt hv.1))
    rw [hF']
    exact hh
  have hF0 : F ⟨0,by norm_num⟩=0 := by
    rw [hF,hW]
    simp only [mul_zero,ancientCompactify,le_refl,ite_true]
    exact hZ
  exact weighted_integral_ode_fixed_point n W F y hy hd hF0

end
end ViramelisIV
#print axioms ViramelisIV.ancient_compact_fixed_generic
