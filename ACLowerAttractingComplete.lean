module
public import ACHighCostExtinction

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_lower_attracting_complete (x m B : ℝ→ℝ) (s q η k c : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q)
    (hη : 0<η) (hk : 1/(2*center q)<k)
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B)
    (hs : m s<center q) :
    (k<1/(2*rootL q c) → Tendsto x atTop (𝓝 (nullcline (center q) k (rootL q c))) ∧ Tendsto m atTop (𝓝 (rootL q c))) ∧
    (1/(2*rootL q c)≤k → Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k)))) := by
  let a:=leftThreshold q
  let b:=center q
  let l:=rootL q c
  let H:=height q
  have ha0 : 0<a := by unfold a leftThreshold; linarith
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  obtain ⟨hal,hlb,_,_⟩:=roots_order q c hq hq1.le hc hH
  have hab : a<b := lt_trans hal hlb
  have ha1 : a<1 := lt_trans hab hb.2
  have hrel : 2*b=1+a := by unfold a b leftThreshold center; ring
  have hHrel : H=(1-b)^2/2 := by unfold H b height center; ring
  obtain ⟨hk1,hd,hp,hf⟩:=active_lower_thresholds q c k hq hq1 hc hH hk
  have hInv := ac_lower_strip_invariant a b c k η s x m B hab hη hd hsol hs
  have hK2Ka : 1/(2*l)<1/(2*a) := (div_lt_div_iff₀ (show 0<2*l by linarith [ha0,hal]) (show 0<2*a by linarith)).mpr (by linarith)
  have hsub : k<1/(2*a) → ∃ t≥s,∀ u≥t,a≤m u ∧ m u<b := by
    intro hkA
    have hI : 0 < inactiveB k a := by
      unfold inactiveB
      have hh := (lt_div_iff₀ (show 0<2*a by linarith)).mp hkA
      nlinarith
    have hex : ∃ t≥s,a≤m t := by
      by_cases h : a≤m s
      · exact ⟨s,le_rfl,h⟩
      · obtain ⟨t,ht,hm⟩:=ac_inactive_reaches_wall a b c k η s x m B ⟨ha0,ha1⟩ hη (by linarith) hI hsol (le_of_not_ge h)
        exact ⟨t,ht,hm.ge⟩
    obtain ⟨t,ht,hmt⟩:=hex
    have hsolt := ac_filippov_after_mono a b c k η s t x m B hsol ht
    have hbound := ac_no_reentry_below a b c k η t x m B hη (by linarith) hI hsolt hmt
    exact ⟨t,ht,fun u hu=>⟨hbound u hu,hInv u (le_trans ht hu)⟩⟩
  constructor
  · intro hk'
    obtain ⟨t,ht,hstrip⟩:=hsub (lt_trans hk' hK2Ka)
    have hsolt := ac_filippov_after_mono a b c k η s t x m B hsol ht
    apply ac_lower_wall_convergence x m B t a b H c k η l hb hη ⟨ha0,hal⟩ hlb hrel hHrel hd
      ⟨(hp hk').1.le,(hp hk').2.le⟩ hsolt hstrip
    intro z _ _
    have hh : activeF b H c l=0 := (root_zero q c hH.le).1
    rw [hh,mul_zero]
  · intro hk'
    by_cases hkA : k<1/(2*a)
    · obtain ⟨t,ht,hstrip⟩:=hsub hkA
      let r:=1/(2*k)
      have har : a<r := (lt_div_iff₀ (show 0<2*k by linarith)).mpr (by
        have hh := (lt_div_iff₀ (show 0<2*a by linarith)).mp hkA
        nlinarith)
      have hrb : r<b := (div_lt_iff₀ (show 0<2*k by linarith)).mpr (by nlinarith)
      have hp0 : nullcline b k r=0 := by
        unfold r nullcline
        have he : k*(1/(2*k))=1/2 := by field_simp [show k≠0 by linarith]
        rw [he,sub_self,zero_div]
      have hsolt := ac_filippov_after_mono a b c k η s t x m B hsol ht
      have hconv := ac_lower_wall_convergence x m B t a b H c k η r hb hη ⟨ha0,har⟩ hrb hrel hHrel hd
        (by rw [hp0]; norm_num) hsolt hstrip (by intro z hz _; rw [hp0,sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hz.le (hf hk'))
      rw [hp0] at hconv
      exact hconv
    · exact ac_high_cost_extinction x m B s a b η k c ⟨ha0,hab⟩ hb.2 hη (le_of_not_gt hkA) hc hsol hInv

end
end ViramelisIV
#print axioms ViramelisIV.ac_lower_attracting_complete
