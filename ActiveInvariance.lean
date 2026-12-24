module
public import ActiveConvergence

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem positive_crossing_impossible (f : ℝ→ℝ) (s b : ℝ)
    (hc : Continuous f) (hstart : b<f s)
    (hder : ∀ t≥s,f t=b → ∃ v>0,HasDerivAt f v t) :
    ∀ t≥s,b<f t := by
  intro t ht
  by_contra hn
  push Not at hn
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' ht hc.continuousOn (show b∈Icc (f t) (f s) from ⟨hn,hstart.le⟩)
  let S:= Icc s t ∩ f ⁻¹' ({b}:Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have hzS : z∈S := ⟨hz,hz'⟩
  obtain ⟨u,hu⟩ := hcS.exists_isLeast ⟨z,hzS⟩
  have hus : s≤u := hu.1.1.1
  have hut : u≤t := hu.1.1.2
  have hfu : f u=b := hu.1.2
  have hus' : s<u := by
    apply lt_of_le_of_ne hus
    intro he
    rw [← he] at hfu
    linarith
  obtain ⟨v,hv,hd⟩ := hder u hus hfu
  have hlim : Tendsto (slope f u) (𝓝[<] u) (𝓝 v) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono u fun a ha=>ne_of_lt ha)
  have he := (tendsto_order.mp hlim).1 0 hv
  have hbefore : ∀ᶠ a : ℝ in 𝓝[<] u,a<u := self_mem_nhdsWithin
  have hafter : ∀ᶠ a : ℝ in 𝓝[<] u,s<a := nhdsWithin_le_nhds (Ioi_mem_nhds hus')
  have hex := ((he.and hbefore).and hafter).exists
  obtain ⟨a,⟨ha,hau⟩,hsa⟩ := hex
  rw [slope_def_field,hfu] at ha
  have hfa : f a<b := by
    rcases div_pos_iff.mp ha with h|h
    · linarith [h.2]
    · linarith [h.1]
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' hsa.le hc.continuousOn (show b∈Icc (f a) (f s) from ⟨hfa.le,hstart.le⟩)
  have hwS : w∈S := ⟨⟨hw.1,le_trans hw.2 (le_trans hau.le hut)⟩,hw'⟩
  have hmin := hu.2 hwS
  linarith [hw.2]

theorem active_upper_strip_invariant (x m : ℝ→ℝ) (s b η k : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hd : 0<1/2-k*b)
    (hc : Continuous m) (hs : b<m s)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    ∀ t≥s,b<m t := by
  apply positive_crossing_impossible m s b hc hs
  intro t ht hm
  refine ⟨activeMVel b η k (x t) (m t),?_,hmd t ht⟩
  rw [hm,activeMVel,activeB]
  unfold M
  simp only [sub_self,mul_zero,add_zero]
  exact mul_pos (mul_pos hη (mul_pos hb.1 (sub_pos.mpr hb.2))) hd

theorem active_lower_strip_invariant (x m : ℝ→ℝ) (s b η k : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hd : 1/2-k*b<0)
    (hc : Continuous m) (hs : m s<b)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    ∀ t≥s,m t<b := by
  have h := positive_crossing_impossible (fun t=>-m t) s (-b) hc.neg (by linarith) (by
    intro t ht hm
    have hm' : m t=b := by linarith
    refine ⟨-activeMVel b η k (x t) (m t),?_,(hmd t ht).neg⟩
    rw [hm',activeMVel,activeB]
    unfold M
    simp only [sub_self,mul_zero,add_zero]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hη (mul_pos hb.1 (sub_pos.mpr hb.2))) hd))
  intro t ht
  linarith [h t ht]

end
end ViramelisIV
#print axioms ViramelisIV.positive_crossing_impossible
#print axioms ViramelisIV.active_upper_strip_invariant
#print axioms ViramelisIV.active_lower_strip_invariant
