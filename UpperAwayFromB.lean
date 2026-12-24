module
public import UpperSmallXExit

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem upper_no_exit_away_from_b (x m : ℝ→ℝ) (s b k η : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hk : 0<k) (hd : 1/2-k*b<0)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hno : ∀ t≥s,b<m t) :
    ∃ r∈Ioo b 1,∀ t≥s,r<m t := by
  let d:=(k*b-1/2)/2
  have hd0 : 0<d := by unfold d; linarith
  let U:=min (b+d) ((b+1)/2)
  have hUb : b<U := lt_min (by linarith) (by linarith [hb.2])
  have hU1 : U<1 := lt_of_le_of_lt (min_le_right _ _) (by linarith [hb.2])
  have hUd : U≤b+d := min_le_left _ _
  let r:=(b+U)/2
  have hrb : b<r := by unfold r; linarith
  have hrU : r<U := by unfold r; linarith
  refine ⟨r,⟨hrb,lt_trans hrU hU1⟩,?_⟩
  intro t ht
  by_contra ht'
  push Not at ht'
  let D:=η*b*(1-U)*d
  have hD : 0<D := mul_pos (mul_pos (mul_pos hη hb.1) (sub_pos.mpr hU1)) hd0
  have hvel (u : ℝ) (hu : t≤u) (hm : m u≤U) : activeMVel b η k (x u) (m u)≤ -D := by
    have hu' := le_trans ht hu
    have hm' := hno u hu'
    have hB : activeB b k (x u) (m u)≤ -d := by
      have hh := mul_nonneg (sub_nonneg.mpr (hstate u hu').1.2.le) (sub_nonneg.mpr hm'.le)
      have hh' := mul_nonneg hk.le (sub_nonneg.mpr hm'.le)
      unfold activeB d at *
      nlinarith
    have hM : b*(1-U)≤M (m u) := by
      unfold M
      exact mul_le_mul hm'.le (by linarith) (sub_nonneg.mpr hU1.le) (hstate u hu').2.1.le
    have hM0 : 0≤M (m u) := mul_nonneg (hstate u hu').2.1.le (sub_nonneg.mpr (hstate u hu').2.2.le)
    have h1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hη.le hM0)
    have h2 := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hM hη.le) (neg_nonpos.mpr hd0.le)
    unfold D activeMVel
    linarith
  have hstay : ∀ u≥t,m u<U := by
    intro u hu
    have hh := positive_crossing_impossible_interval (fun z=>-m z) t u (-U) hu
      (fun z hz=>(hmd z (le_trans ht hz.1)).neg.continuousAt.continuousWithinAt)
      (by linarith [ht',hrU]) (by
        intro z hz hzero
        have hmu : m z=U := by linarith
        have hv := hvel z hz.1 hmu.le
        exact ⟨-activeMVel b η k (x z) (m z),by linarith,(hmd z (le_trans ht hz.1)).neg⟩)
    linarith
  let T:=t+2/D
  have hT : t≤T := le_add_of_nonneg_right (div_nonneg (by norm_num) hD.le)
  have he := right_deriv_upper_bound m (fun u=>activeMVel b η k (x u) (m u)) t T (-D) hT
    (fun z hz=>(hmd z (le_trans ht hz.1)).continuousAt.continuousWithinAt)
    (fun z hz=>(hmd z (le_trans ht hz.1.le)).hasDerivWithinAt)
    (fun z hz=>hvel z hz.1.le (hstay z hz.1.le).le)
  have hprod : (-D)*(T-t)= -2 := by unfold T; field_simp [hD.ne']; ring
  rw [hprod] at he
  linarith [(hstate T (le_trans ht hT)).2.1,(hstate t ht).2.2]

theorem upper_confined_entropy_diverges (x m : ℝ→ℝ) (s b r p η a n : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (ha : b<a) (hn : n<1)
    (hm : ∀ t≥s,m t∈Icc a n)
    (hV : Tendsto (fun t=>activeEnergy b r p η (x t) (m t)) atTop atTop) :
    Tendsto (fun t=>binaryEntropyGap p (x t)) atTop atTop := by
  have hc : ContinuousOn (stripPotential b r η) (Icc a n) := by
    intro m hm
    have hh : b<m ∧ m<1 := ⟨lt_of_lt_of_le ha hm.1,lt_of_le_of_lt hm.2 hn⟩
    exact (strip_potential_deriv b 0 0 η m r hb hη.ne' ⟨lt_trans hb.1 hh.1,hh.2⟩ hh.1.ne').continuousAt.continuousWithinAt
  have hcompact := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨C,hC⟩ := hcompact.bddAbove
  apply tendsto_atTop.mpr
  intro u
  filter_upwards [eventually_ge_atTop s,tendsto_atTop.mp hV (u+C-stripPotential b r η r)] with t ht hV'
  have hP := hC ⟨m t,hm t ht,rfl⟩
  change u+C-stripPotential b r η r≤activeEnergy b r p η (x t) (m t) at hV'
  unfold activeEnergy at hV'
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.upper_no_exit_away_from_b
#print axioms ViramelisIV.upper_confined_entropy_diverges
