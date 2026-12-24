module
public import ShootingEnergy

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_uniform_energy_growth (b H c k η m l : ℝ)
    (hb : 0<b ∧ b<1) (hm : 0<m ∧ m<b) (hl : 0<l ∧ l<b)
    (hη : 0<η) (hk : k<1/(2*b)) (hf : activeF b H c l=0) :
    ((1/(2*b)-k)/(2*η*b))*(m-l)^2 ≤
      (shootingF b k m-shootingF b k l)*shootingG b H c η m := by
  let d:=1/(2*b)-k
  have hd : 0<d := sub_pos.mpr hk
  have hM : 0<M m ∧ M m≤1 := by
    unfold M
    exact ⟨mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb.2)),by nlinarith [sq_nonneg (m-1/2)]⟩
  have hp : 0<(b-m)*(b-l) := mul_pos (sub_pos.mpr hm.2) (sub_pos.mpr hl.2)
  have he : shootingF b k m-shootingF b k l = d*b*(m-l)/((b-m)*(b-l)) := by
    unfold shootingF shootingH d
    field_simp [hb.1.ne',sub_ne_zero.mpr hm.2.ne',sub_ne_zero.mpr hl.2.ne']
    ring
  have heG : activeF b H c m=(m-l)*(2*b-m-l)/2 := by unfold activeF at *; nlinarith
  let D:=2*η*M m*(b-m)^2*(b-l)
  have hD : 0<D := by
    unfold D
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hη) hM.1) (sq_pos_of_ne_zero (sub_ne_zero.mpr hm.2.ne'))) (sub_pos.mpr hl.2)
  have hDmax : D≤2*η*b^2*(b-l) := by
    have hs : (b-m)^2≤b^2 := by nlinarith [mul_nonneg hm.1.le (show 0≤2*b-m by linarith [hm.2])]
    have hm' : M m*(b-m)^2≤b^2 := by
      have hh := mul_le_mul hM.2 hs (sq_nonneg _) (by norm_num : (0:ℝ)≤1)
      linarith
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (show 0≤2*η by positivity)) (sub_nonneg.mpr hl.2.le)
    unfold D
    nlinarith only [h]
  have hR : d/(2*η*b)≤d*b*(2*b-m-l)/D := by
    apply (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hη) hb.1) hD).mpr
    have h1 := mul_le_mul_of_nonneg_left hDmax hd.le
    have h2 := mul_le_mul_of_nonneg_left (show b-l≤2*b-m-l by linarith [hm.2])
      (show 0≤d*(2*η*b^2) by positivity)
    nlinarith only [h1,h2]
  rw [he,shootingG,heG]
  have heq : d*b*(m-l)/((b-m)*(b-l))*((m-l)*(2*b-m-l)/2/(η*M m*(b-m))) =
      (d*b*(2*b-m-l)/D)*(m-l)^2 := by
    unfold D
    field_simp [hη.ne',hM.1.ne',sub_ne_zero.mpr hm.2.ne',sub_ne_zero.mpr hl.2.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_right hR (sq_nonneg _)

theorem shooting_w_derivative_bound (b H c k η a n : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a) (hn : n<b) (hη : 0<η) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈Icc 0 1,∀ m∈Icc a n,
      |shootingSlope b k m*(shootingF b k m-x)-X x*shootingG b H c η m|≤C := by
  let S : Set (ℝ×ℝ) := Icc 0 1 ×ˢ Icc a n
  let F:=fun z : ℝ×ℝ=>shootingSlope b k z.2*(shootingF b k z.2-z.1)-X z.1*shootingG b H c η z.2
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn F S := by
    intro z hz
    have hm : 0<z.2 ∧ z.2<b := ⟨lt_of_lt_of_le ha hz.2.1,lt_of_le_of_lt hz.2.2 hn⟩
    have hF : ContinuousAt (shootingF b k) z.2 := (shootingF_derivative b k z.2 hm.2.ne).continuousAt
    have hSlope : ContinuousAt (shootingSlope b k) z.2 := by
      have hcNum : ContinuousAt (fun _ : ℝ=>(1/(2*b)-k)*b) z.2 := continuousAt_const
      have hcDen : ContinuousAt (fun m : ℝ=>(b-m)^2) z.2 := by fun_prop
      exact hcNum.div hcDen (sq_pos_of_ne_zero (sub_ne_zero.mpr hm.2.ne')).ne'
    have hG : ContinuousAt (shootingG b H c η) z.2 := by
      have hcNum : ContinuousAt (activeF b H c) z.2 := by unfold activeF; fun_prop
      have hcDen : ContinuousAt (fun m : ℝ=>η*M m*(b-m)) z.2 := by unfold M; fun_prop
      exact hcNum.div hcDen (by unfold M; exact (mul_pos (mul_pos hη (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb.2)))) (sub_pos.mpr hm.2)).ne')
    have hX : ContinuousAt X z.1 := by unfold X; fun_prop
    exact (((hSlope.comp continuous_snd.continuousAt).mul ((hF.comp continuous_snd.continuousAt).sub continuous_fst.continuousAt)).sub
      ((hX.comp continuous_fst.continuousAt).mul (hG.comp continuous_snd.continuousAt))).continuousWithinAt
  have hca := hc.image_of_continuousOn hcont.abs
  obtain ⟨C,hC⟩ := hca.bddAbove
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx m hm
  exact le_trans (hC ⟨(x,m),⟨hx,hm⟩,rfl⟩) (le_max_left _ _)

end
end ViramelisIV
#print axioms ViramelisIV.shooting_uniform_energy_growth
#print axioms ViramelisIV.shooting_w_derivative_bound
