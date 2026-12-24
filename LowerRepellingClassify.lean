module
public import LowerRepellingPhysical

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shootingF_eq_nullcline (b k m : ℝ) (hb : 0<b) (hm : m<b) :
    shootingF b k m=nullcline b k m := by
  unfold shootingF shootingH nullcline
  field_simp [hb.ne',sub_ne_zero.mpr hm.ne,sub_ne_zero.mpr hm.ne']
  ring

theorem lower_repelling_confined_limit (x m : ℝ→ℝ) (s a b l n H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b)
    (hη : 0<η) (hk : k<1/(2*b)) (hf : activeF b H c l=0)
    (hFa : 0<shootingF b k a) (hFn : shootingF b k n=1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (a≤m t ∧ m t≤n))
    (hstart : x s≠nullcline b k l ∨ m s≠l)
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 n) := by
  have hl' : 0<l ∧ l<b := ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩
  have hF := shooting_F_strictMono b k hb.1 hk
  have hp : 0<nullcline b k l ∧ nullcline b k l<1 := by
    rw [←shootingF_eq_nullcline b k l hb.1 hl'.2]
    refine ⟨lt_trans hFa (hF ⟨ha.1,lt_trans ha.2 hl'.2⟩ hl' ha.2),?_⟩
    rw [←hFn]
    exact hF hl' ⟨lt_trans hl'.1 hl.1,hl.2⟩ hl.1
  have hd : 0<1/2-k*b := by
    have hh := (lt_div_iff₀ (show 0<2*b by linarith [hb.1])).mp hk
    nlinarith
  have hstate' : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1) := by
    intro t ht
    exact ⟨(hstate t ht).1,lt_of_lt_of_le ha.1 (hstate t ht).2.1,lt_trans (lt_of_le_of_lt (hstate t ht).2.2 hl.2) hb.2⟩
  have hV := active_repelling_energy_diverges x m s b H c η k l hb hη ⟨hl'.1,lt_trans hl'.2 hb.2⟩ hp hf
    (Or.inl ⟨hl'.2,hd,fun t ht=>lt_of_le_of_lt (hstate t ht).2.2 hl.2⟩) hstate' hxd hmd hstart
  have hE := shooting_confined_entropy_diverges x m s b l (nullcline b k l) η a n hb hη ha.1 hl.2
    (fun t ht=>(hstate t ht).2) hV
  have hc : ContinuousOn x (Ici s) := fun t ht=>(hxd t ht).continuousAt.continuousWithinAt
  have hx := (entropy_diverges_boundary_limit x s (nullcline b k l) hp hc (fun t ht=>(hstate t ht).1) hE).resolve_left
    (lower_confined_physical_x_not_zero x m s a b n k η hb ha.1 hl.2 hk hη hFa hstate hmd)
  exact ⟨hx,lower_confined_physical_m_limit x m s a b n k η hb ha.1 (lt_trans ha.2 hl.1) hl.2 hk hη hFn hstate hmd hx⟩

theorem lower_escape_from_above_n (x m : ℝ→ℝ) (s a b n k η : ℝ)
    (hb : 0<b ∧ b<1) (hn : 0<n ∧ n<b) (hk : k<1) (hη : 0<η)
    (hab : 2*b=1+a) (hN : (1-k)*n=a/2)
    (hstart : n<m s) (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    ∃ t≥s,b≤m t := by
  by_contra hn'
  push Not at hn'
  let r:=(n+m s)/2
  have hnr : n<r := by unfold r; linarith
  have hrs : r<m s := by unfold r; linarith
  have hrb : r<b := lt_trans hrs (hn' s le_rfl)
  let D:=η*r*(1-b)*(1-k)*(r-n)
  have hD : 0<D := mul_pos (mul_pos (mul_pos (mul_pos hη (lt_trans hn.1 hnr)) (sub_pos.mpr hb.2)) (sub_pos.mpr hk)) (sub_pos.mpr hnr)
  have hvel (t : ℝ) (ht : s≤t) (hm : r≤m t) : D≤activeMVel b η k (x t) (m t) := by
    have hB : (1-k)*(r-n)≤activeB b k (x t) (m t) := by
      have h1 := mul_nonneg (sub_nonneg.mpr (hstate t ht).1.2.le) (sub_nonneg.mpr (hn' t ht).le)
      have h2 := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hk.le)
      unfold activeB
      nlinarith
    have hM : r*(1-b)≤M (m t) := by
      unfold M
      exact mul_le_mul hm (by linarith [hn' t ht]) (sub_nonneg.mpr hb.2.le) (hstate t ht).2.1.le
    have hM0 : 0≤M (m t) := mul_nonneg (hstate t ht).2.1.le (sub_nonneg.mpr (hstate t ht).2.2.le)
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hM hη.le) hB
      (mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hnr.le)) (mul_nonneg hη.le hM0)
    unfold D activeMVel
    nlinarith only [h]
  have hstay : ∀ t≥s,r<m t := by
    intro t ht
    have hh := positive_crossing_impossible_interval m s t r ht
      (fun z hz=>(hmd z hz.1).continuousAt.continuousWithinAt) hrs
      (fun z hz he=>⟨activeMVel b η k (x z) (m z),lt_of_lt_of_le hD (hvel z hz.1 he.ge),hmd z hz.1⟩)
    exact hh
  let T:=s+2/D
  have hT : s≤T := le_add_of_nonneg_right (div_nonneg (by norm_num) hD.le)
  have hh := right_deriv_lower_bound m (fun u=>activeMVel b η k (x u) (m u)) s T D hT
    (fun z hz=>(hmd z hz.1).continuousAt.continuousWithinAt)
    (fun z hz=>(hmd z hz.1.le).hasDerivWithinAt)
    (fun z hz=>hvel z hz.1.le (hstay z hz.1.le).le)
  have he : D*(T-s)=2 := by unfold T; field_simp [hD.ne']; ring
  rw [he] at hh
  linarith [(hstate s le_rfl).2.1,(hstate T hT).2.2]

end
end ViramelisIV
#print axioms ViramelisIV.shootingF_eq_nullcline
#print axioms ViramelisIV.lower_repelling_confined_limit
#print axioms ViramelisIV.lower_escape_from_above_n
