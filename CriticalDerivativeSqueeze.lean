module
public import DirectionalCriticalSide

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem derivative_from_directional_brackets (K : ℝ→ℝ) (k Ik Ic : ℝ)
    (hK : K 0=k) (hIk : 0<Ik)
    (hdir : ∀ κ : ℝ,∃ δ>0,∀ p,|p|<δ →
      (0<(κ*Ik-Ic)*p → K p<k+κ*p) ∧ ((κ*Ik-Ic)*p<0 → k+κ*p<K p)) :
    HasDerivAt K (Ic/Ik) 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d:=Ic/Ik
  let κlo:=d-ε/2
  let κhi:=d+ε/2
  have hd : d*Ik=Ic := div_mul_cancel₀ _ hIk.ne'
  have hpos : 0<(ε/2)*Ik := mul_pos (div_pos hε (by norm_num)) hIk
  have hlo : κlo*Ik-Ic<0 := by unfold κlo; nlinarith
  have hhi : 0<κhi*Ik-Ic := by unfold κhi; nlinarith
  obtain ⟨δlo,hδlo,hlo'⟩ := hdir κlo
  obtain ⟨δhi,hδhi,hhi'⟩ := hdir κhi
  have hnear : ∀ᶠ p in 𝓝 (0:ℝ),|p|<min δlo δhi := by
    have hh := Metric.ball_mem_nhds (0:ℝ) (lt_min hδlo hδhi)
    filter_upwards [hh] with p hp
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hp
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with p hp hp0
  have hp0' : p≠0 := hp0
  have hpL : |p|<δlo := lt_of_lt_of_le hp (min_le_left _ _)
  have hpH : |p|<δhi := lt_of_lt_of_le hp (min_le_right _ _)
  rw [Real.dist_eq,slope_def_field,hK,sub_zero,abs_lt]
  change -ε<(K p-k)/p-d ∧ (K p-k)/p-d<ε
  rcases lt_or_gt_of_ne hp0' with hpneg|hppos
  · have hL := (hlo' p hpL).1 (mul_pos_of_neg_of_neg hlo hpneg)
    have hH := (hhi' p hpH).2 (mul_neg_of_pos_of_neg hhi hpneg)
    have hleft : κlo<(K p-k)/p := (lt_div_iff_of_neg hpneg).mpr (by linarith)
    have hright : (K p-k)/p<κhi := (div_lt_iff_of_neg hpneg).mpr (by linarith)
    unfold κlo at hleft
    unfold κhi at hright
    constructor <;> linarith
  · have hL := (hlo' p hpL).2 (mul_neg_of_neg_of_pos hlo hppos)
    have hH := (hhi' p hpH).1 (mul_pos hhi hppos)
    have hleft : κlo<(K p-k)/p := (lt_div_iff₀ hppos).mpr (by linarith)
    have hright : (K p-k)/p<κhi := (div_lt_iff₀ hppos).mpr (by linarith)
    unfold κlo at hleft
    unfold κhi at hright
    constructor <;> linarith

end
end ViramelisIV
#print axioms ViramelisIV.derivative_from_directional_brackets