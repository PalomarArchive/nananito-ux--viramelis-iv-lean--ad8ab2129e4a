module
public import AncientCompactificationAt

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ancient_compact_fixed_generic_at
    (G : ℝ→ℝ→ℝ) (Y : ℝ→ℝ) (Z ε T : ℝ) (hT:T<0) (n : ℕ)
    (W F : C(SmoothUnitInterval,ℝ))
    (hY : ∀ t<0,HasDerivAt Y (G (ε*Real.exp t) (Y t)) t)
    (hZ : G 0 Z=0)
    (hW : ∀ v:SmoothUnitInterval,W v=ancientCompactifyAt Y Z T v)
    (hF : ∀ v:SmoothUnitInterval,F v=G (ε*Real.exp T*v.val) (W v)) :
    weightedUnitIntegralCLM n (F+((n:ℝ)+1) • W)=W := by
  let y:=ancientCompactifyAt Y Z T
  have hy (v:ℝ) (hv:v∈Icc (0:ℝ) 1) : W ⟨v,hv⟩=y v := hW ⟨v,hv⟩
  have hd (v:ℝ) (hv:v∈Ioo (0:ℝ) 1) : HasDerivAt y (F ⟨v,Ioo_subset_Icc_self hv⟩/v) v := by
    have ht : Real.log v+T<0 := by linarith [Real.log_neg hv.1 hv.2]
    have hh := ancient_compactify_at_derivative Y Z T v _ hv.1 (hY (Real.log v+T) ht)
    have hscale : ε*Real.exp (Real.log v+T)=ε*Real.exp T*v := by
      rw [Real.exp_add,Real.exp_log hv.1]
      ring
    rw [hscale] at hh
    have hF' : F ⟨v,Ioo_subset_Icc_self hv⟩=G (ε*Real.exp T*v) (Y (Real.log v+T)) := by
      rw [hF,hW]
      exact congrArg (fun z=>G (ε*Real.exp T*v) z) (ite_eq_right (not_le_of_gt hv.1))
    rw [hF']
    exact hh
  have hF0 : F ⟨0,by norm_num⟩=0 := by
    rw [hF,hW]
    simp only [mul_zero,ancientCompactifyAt,le_refl,ite_true]
    exact hZ
  exact weighted_integral_ode_fixed_point n W F y hy hd hF0

end
end ViramelisIV
#print axioms ViramelisIV.ancient_compact_fixed_generic_at
