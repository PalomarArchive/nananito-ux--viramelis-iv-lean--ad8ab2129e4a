module
public import ForwardRepulsionZero
public import ShootingUnique

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem scalar_difference_no_zero (D : ℝ→ℝ) (s t C : ℝ)
    (_hst : s≤t) (_hC : 0≤C) (h0 : D s≠0)
    (hD : ∀ u∈Icc s t,∃ v,HasDerivAt D v u ∧ |v|≤C*|D u|) :
    ∀ u∈Icc s t,D u≠0 := by
  let F:=fun z=>Real.exp (2*C*z)*(D z)^2
  have hc : ContinuousOn F (Icc s t) := by
    have hDc : ContinuousOn D (Icc s t) := fun z hz=>((hD z hz).choose_spec.1).continuousAt.continuousWithinAt
    unfold F
    fun_prop
  have hFd (z : ℝ) (hz : z∈Icc s t) : ∃ v,HasDerivAt F v z ∧ 0≤v := by
    obtain ⟨v,hv,habs⟩:=hD z hz
    have hmul : -(C*(D z)^2)≤D z*v := by
      have hh := mul_le_mul_of_nonneg_left habs (abs_nonneg (D z))
      rw [←abs_mul] at hh
      have heq : |D z| *(C*|D z|)=C*(D z)^2 := by rw [←sq_abs (D z)]; ring
      rw [heq] at hh
      exact le_trans (neg_le_neg hh) (neg_abs_le _)
    have hE := (((hasDerivAt_id z).const_mul (2*C)).exp)
    have h := hE.mul (hv.pow 2)
    refine ⟨Real.exp (2*C*z)*(2*C*(D z)^2+2*(D z)*v),?_,?_⟩
    · convert h using 1
      · rfl
      · simp only [id_eq,mul_one,Pi.pow_apply]
        norm_num; ring
    · exact mul_nonneg (Real.exp_pos _).le (by linarith)
  intro u hu hzero
  have hslt : s<u := lt_of_le_of_ne hu.1 (by intro h; exact h0 (h ▸ hzero))
  have hmono : F s≤F u := by
    apply neg_le_neg_iff.mp
    apply derivative_nonpositive_endpoint (fun z=>-F z) (fun z=>-(deriv F z)) s u hslt
    · exact (hc.mono (Icc_subset_Icc_right hu.2)).neg
    · intro z hz
      have hh := hFd z ⟨hz.1.le,le_trans hz.2.le hu.2⟩
      obtain ⟨v,hv,_⟩ := hh
      rw [hv.deriv]
      exact hv.neg
    · intro z hz
      obtain ⟨v,hv,hv0⟩ := hFd z ⟨hz.1.le,le_trans hz.2.le hu.2⟩
      rw [hv.deriv]
      exact neg_nonpos.mpr hv0
  have hFs : 0<F s := mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero h0)
  unfold F at hmono
  rw [hzero] at hmono
  simp at hmono
  exact (not_le_of_gt hFs) hmono

theorem scalar_difference_preserves_sign (D : ℝ→ℝ) (s t C : ℝ)
    (hst : s≤t) (hC : 0≤C)
    (hD : ∀ u∈Icc s t,∃ v,HasDerivAt D v u ∧ |v|≤C*|D u|) :
    (0<D s → ∀ u∈Icc s t,0<D u) ∧ (D s<0 → ∀ u∈Icc s t,D u<0) := by
  have hc : ContinuousOn D (Icc s t) := fun z hz=>((hD z hz).choose_spec.1).continuousAt.continuousWithinAt
  constructor
  · intro hs u hu
    by_contra hn
    push Not at hn
    obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc' hu.1 (hc.mono (Icc_subset_Icc_right hu.2)) (show (0:ℝ)∈Icc (D u) (D s) from ⟨hn,hs.le⟩)
    exact scalar_difference_no_zero D s t C hst hC hs.ne' hD v ⟨hv.1,le_trans hv.2 hu.2⟩ hv0
  · intro hs u hu
    by_contra hn
    push Not at hn
    obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc hu.1 (hc.mono (Icc_subset_Icc_right hu.2)) (show (0:ℝ)∈Icc (D s) (D u) from ⟨hs.le,hn⟩)
    exact scalar_difference_no_zero D s t C hst hC hs.ne hD v ⟨hv.1,le_trans hv.2 hu.2⟩ hv0

end
end ViramelisIV
#print axioms ViramelisIV.scalar_difference_no_zero
#print axioms ViramelisIV.scalar_difference_preserves_sign
