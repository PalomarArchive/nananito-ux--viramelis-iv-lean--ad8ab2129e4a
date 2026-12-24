module
public import UpperHighNoSource

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem upper_no_source_forces_exit (x m : ℝ→ℝ) (s a b H c k η u : ℝ)
    (ha : 0<a) (hb : 0<b ∧ b<1) (hu : b<u ∧ u<1) (hab : 2*b=1+a)
    (hη : 0<η) (hk : 0<k) (hd : 1/2-k*b<0) (hf : activeF b H c u=0)
    (hp : 1≤nullcline b k u)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    ∃ t≥s,m t≤b := by
  by_contra hno
  push Not at hno
  have hex : ∃ t≥s,m t<u := by
    by_contra hn
    push Not at hn
    exact upper_high_tail_impossible_no_source x m s b H c k η u hb hu hη hk hd hf hp hstate hxd hmd hn
  obtain ⟨t,ht,htm⟩:=hex
  let r:=(m t+u)/2
  have hmr : m t<r := by unfold r; linarith
  have hru : r<u := by unfold r; linarith
  have hrb : b<r := lt_trans (hno t ht) hmr
  have hp' : (1-k)*u≤a/2 := by
    unfold nullcline at hp
    have hh := (le_div_iff₀ (sub_pos.mpr hu.1)).mp hp
    nlinarith
  let δ:=if k<1 then (1-k)*(u-r) else a/2
  have hδ : 0<δ := by
    unfold δ
    split_ifs with h
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr hru)
    · exact div_pos ha (by norm_num)
  let D:=η*b*(1-r)*δ
  have hD : 0<D := mul_pos (mul_pos (mul_pos hη hb.1) (by linarith [hru,hu.2])) hδ
  have hv (z : ℝ) (hz : t≤z) (hm : m z≤r) : activeMVel b η k (x z) (m z)≤ -D := by
    have hsZ := le_trans ht hz
    have hbZ:=hno z hsZ
    have hh := mul_nonneg (sub_nonneg.mpr (hstate z hsZ).1.2.le) (sub_nonneg.mpr hbZ.le)
    have hB : activeB b k (x z) (m z)≤ -δ := by
      unfold δ activeB
      split_ifs with h
      · have hh' := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h.le)
        nlinarith
      · have hh' := mul_nonpos_of_nonpos_of_nonneg (show 1-k≤0 by linarith) (hstate z hsZ).2.1.le
        nlinarith
    have hM : b*(1-r)≤M (m z) := by
      unfold M
      exact mul_le_mul hbZ.le (by linarith) (show 0≤1-r by linarith [hru,hu.2]) (hstate z hsZ).2.1.le
    have hM0 : 0≤M (m z) := mul_nonneg (hstate z hsZ).2.1.le (sub_nonneg.mpr (hstate z hsZ).2.2.le)
    have h1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hη.le hM0)
    have h2 := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hM hη.le) (neg_nonpos.mpr hδ.le)
    unfold D activeMVel
    linarith
  have hstay : ∀ z≥t,m z<r := by
    intro z hz
    have hh := positive_crossing_impossible_interval (fun v=>-m v) t z (-r) hz
      (fun v hv'=>(hmd v (le_trans ht hv'.1)).neg.continuousAt.continuousWithinAt)
      (by linarith [hmr]) (by
        intro v hv' hzero
        have hmu : m v=r := by linarith
        have hv1 := hv v hv'.1 hmu.le
        exact ⟨-activeMVel b η k (x v) (m v),by linarith,(hmd v (le_trans ht hv'.1)).neg⟩)
    linarith
  let T:=t+2/D
  have hT : t≤T := le_add_of_nonneg_right (div_nonneg (by norm_num) hD.le)
  have he := right_deriv_upper_bound m (fun v=>activeMVel b η k (x v) (m v)) t T (-D) hT
    (fun z hz=>(hmd z (le_trans ht hz.1)).continuousAt.continuousWithinAt)
    (fun z hz=>(hmd z (le_trans ht hz.1.le)).hasDerivWithinAt)
    (fun z hz=>hv z hz.1.le (hstay z hz.1.le).le)
  have hprod : (-D)*(T-t)= -2 := by unfold T; field_simp [hD.ne']; ring
  rw [hprod] at he
  linarith [(hstate T (le_trans ht hT)).2.1,(hstate t ht).2.2]

end
end ViramelisIV
#print axioms ViramelisIV.upper_no_source_forces_exit
