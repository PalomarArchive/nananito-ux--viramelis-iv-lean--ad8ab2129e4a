module
public import UpperAwayFromB

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem upper_confined_m_limit_one (x m : ℝ→ℝ) (s a b r u n k η : ℝ)
    (hb : 0<b ∧ b<1) (hr : b<r) (hu : u<1) (hn : b<n ∧ n<u)
    (hk : k<1) (hη : 0<η) (hab : 2*b=1+a) (hN : (1-k)*n=a/2)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (r≤m t ∧ m t≤u))
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t)
    (hx : Tendsto x atTop (𝓝 1)) :
    Tendsto m atTop (𝓝 n) := by
  let d:=η*r*(1-u)
  have hd : 0<d := mul_pos (mul_pos hη (lt_trans hb.1 hr)) (sub_pos.mpr hu)
  have hM (t : ℝ) (ht : s≤t) : d≤η*M (m t) := by
    have hh := (hstate t ht).2
    have h : r*(1-u)≤M (m t) := by
      unfold M
      exact mul_le_mul hh.1 (by linarith [hh.2]) (sub_nonneg.mpr hu.le) (le_trans (lt_trans hb.1 hr).le hh.1)
    unfold d
    nlinarith only [mul_le_mul_of_nonneg_left h hη.le]
  have hB (t : ℝ) (ht : s≤t) : activeB b k (x t) (m t)= (1-k)*(m t-n)-(1-x t)*(m t-b) := by
    unfold activeB
    nlinarith only [hab,hN]
  apply tendsto_order.mpr
  constructor
  · intro y hy
    let h:=(y+n)/2
    have hyh : y<h := by unfold h; linarith
    have hhn : h<n := by unfold h; linarith
    let δ:=(1-k)*(n-h)
    have hδ : 0<δ := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hhn)
    let D:=d*δ
    have hD : 0<D := mul_pos hd hδ
    have hv (t : ℝ) (ht : s≤t) (hm : m t≤h) : activeMVel b η k (x t) (m t)≤ -D := by
      have hh := hstate t ht
      have h1 := mul_nonneg (sub_nonneg.mpr hh.1.2.le) (sub_nonneg.mpr (le_trans hr.le hh.2.1))
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hm n) (sub_nonneg.mpr hk.le)
      have hB' : activeB b k (x t) (m t)≤ -δ := by rw [hB t ht]; unfold δ; linarith
      have h3 := mul_le_mul_of_nonneg_left hB' (le_trans hd.le (hM t ht))
      have h4 := mul_le_mul_of_nonpos_right (hM t ht) (neg_nonpos.mpr hδ.le)
      unfold activeMVel D
      linarith
    filter_upwards [eventually_ge_atTop s] with t ht
    by_contra hnt
    push Not at hnt
    have hmh : m t<h := lt_of_le_of_lt hnt hyh
    have hstay : ∀ v≥t,m v<h := by
      intro v hv'
      have hcross := positive_crossing_impossible_interval (fun z=>-m z) t v (-h) hv'
        (fun z hz=>(hmd z (le_trans ht hz.1)).neg.continuousAt.continuousWithinAt)
        (by linarith) (by
          intro z hz hzero
          have hh : m z=h := by linarith
          have hh' := hv z (le_trans ht hz.1) hh.le
          exact ⟨-activeMVel b η k (x z) (m z),by linarith,(hmd z (le_trans ht hz.1)).neg⟩)
      linarith
    let T:=t+2/D
    have hT : t≤T := le_add_of_nonneg_right (div_nonneg (by norm_num) hD.le)
    have he := right_deriv_upper_bound m (fun u=>activeMVel b η k (x u) (m u)) t T (-D) hT
      (fun z hz=>(hmd z (le_trans ht hz.1)).continuousAt.continuousWithinAt)
      (fun z hz=>(hmd z (le_trans ht hz.1.le)).hasDerivWithinAt)
      (fun z hz=>hv z (le_trans ht hz.1.le) (hstay z hz.1.le).le)
    have hprod : (-D)*(T-t)= -2 := by unfold T; field_simp [hD.ne']; ring
    rw [hprod] at he
    linarith [(hstate T (le_trans ht hT)).2.1,(hstate t ht).2.2,hr,hb.1,hu]
  · intro y hy
    let h:=(y+n)/2
    have hhy : h<y := by unfold h; linarith
    have hnh : n<h := by unfold h; linarith
    let δ:=(1-k)*(h-n)/2
    have hδ : 0<δ := div_pos (mul_pos (sub_pos.mpr hk) (sub_pos.mpr hnh)) (by norm_num)
    let D:=d*δ
    have hD : 0<D := mul_pos hd hδ
    obtain ⟨T0,hT0⟩:=eventually_atTop.1 ((tendsto_order.mp hx).1 (1-δ) (by linarith))
    let S:=max s T0
    have hv (t : ℝ) (ht : S≤t) (hm : h≤m t) : D≤activeMVel b η k (x t) (m t) := by
      have hts := le_trans (le_max_left _ _) ht
      have hh := hstate t hts
      have h1 := mul_nonneg (sub_nonneg.mpr hh.1.2.le) (show 0≤1-(m t-b) by linarith [hh.2.2,hu,hb.1])
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hm n) (sub_nonneg.mpr hk.le)
      have hxt := hT0 t (le_trans (le_max_right _ _) ht)
      have hB' : δ≤activeB b k (x t) (m t) := by rw [hB t hts]; unfold δ at *; linarith
      unfold activeMVel D
      exact mul_le_mul (hM t hts) hB' hδ.le (le_trans hd.le (hM t hts))
    filter_upwards [eventually_ge_atTop S] with t ht
    by_contra hnt
    push Not at hnt
    have hmh : h<m t := lt_of_lt_of_le hhy hnt
    have hstay : ∀ v≥t,h<m v := by
      intro v hv'
      apply positive_crossing_impossible_interval m t v h hv'
        (fun z hz=>(hmd z (le_trans (le_max_left s T0) (le_trans ht hz.1))).continuousAt.continuousWithinAt) hmh
      intro z hz he
      have hh := hv z (le_trans ht hz.1) he.ge
      exact ⟨activeMVel b η k (x z) (m z),lt_of_lt_of_le hD hh,hmd z (le_trans (le_max_left s T0) (le_trans ht hz.1))⟩
    let T:=t+2/D
    have hT : t≤T := le_add_of_nonneg_right (div_nonneg (by norm_num) hD.le)
    have he := right_deriv_lower_bound m (fun u=>activeMVel b η k (x u) (m u)) t T D hT
      (fun z hz=>(hmd z (le_trans (le_max_left s T0) (le_trans ht hz.1))).continuousAt.continuousWithinAt)
      (fun z hz=>(hmd z (le_trans (le_max_left s T0) (le_trans ht hz.1.le))).hasDerivWithinAt)
      (fun z hz=>hv z (le_trans ht hz.1.le) (hstay z hz.1.le).le)
    have hprod : D*(T-t)=2 := by unfold T; field_simp [hD.ne']; ring
    rw [hprod] at he
    linarith [(hstate T (le_trans (le_max_left s T0) (le_trans ht hT))).2.2,(hstate t (le_trans (le_max_left s T0) ht)).2.1,hr,hb.1,hu]

end
end ViramelisIV
#print axioms ViramelisIV.upper_confined_m_limit_one
