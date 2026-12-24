module
public import PerfectDissipation

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem perfect_extinct_equilibrium_limit (x m : ℝ→ℝ) (s η k c : ℝ)
    (hη : 0<η) (hk : 1/2<k) (hk1 : k≠1)
    (hf : (1/(2*k))*(1-1/(2*k))/2-c≤0)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k))) := by
  let r : ℝ := 1/(2*k)
  have hk2 : 0<2*k := by linarith
  have hr : 0<r ∧ r<1 := ⟨div_pos (by norm_num) hk2,(div_lt_iff₀ hk2).mpr (by linarith)⟩
  have hrb : r≠1/2 := by
    intro h
    have hh := (div_eq_iff hk2.ne').mp h
    exact hk1 (by linarith)
  have heq : activeB (1/2) k 0 r=0 := by
    unfold r activeB
    field_simp [show k≠0 by linarith]
    ring
  have h1 : ∀ z, 0<z → z<1 → (z-(0:ℝ))*(r*(1-r)/2-c)≤0 := by
    intro z hz hzz
    rw [sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hz.le hf
  have h2 : ∀ z, 0<z → z<1 → (z+(0:ℝ))/2-k≤-(k-1/2) := by
    intro z hz hzz; linarith
  exact perfect_signal_convergence_from_dissipation x m s η k c 0 r (k-1/2) hη
    (by linarith) (by norm_num) hr hrb heq hstate hxd hmd h1 h2

theorem perfect_upper_equilibrium_limit (x m : ℝ→ℝ) (s η k c u : ℝ)
    (hη : 0<η) (hu : 1/2<u ∧ u<1)
    (hk : 1/(2*u)<k ∧ k<1) (hf : u*(1-u)/2-c=0)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 (nullcline (1/2) k u)) ∧ Tendsto m atTop (𝓝 u) := by
  let p:=nullcline (1/2) k u
  have h2u : 0<2*u := by linarith [hu.1]
  have hp0 : 0<p := by
    unfold p nullcline
    apply div_pos _ (by linarith [hu.1])
    have hh := (div_lt_iff₀ h2u).mp hk.1
    nlinarith
  have hp1 : p<1 := by
    unfold p nullcline
    apply (div_lt_iff₀ (by linarith [hu.1] : 0<u-1/2)).mpr
    nlinarith [mul_pos (show 0<1-k by linarith [hk.2]) (show 0<u by linarith [hu.1])]
  have heq : activeB (1/2) k p u=0 := by rw [activeB_factor _ _ _ _ (by linarith [hu.1])]; simp [p]
  have he : 2*k-1-p=(1-k)*(1-u)/(u-1/2) := by
    unfold p nullcline
    field_simp [show 2*u-1≠0 by linarith [hu.1],show u-1/2≠0 by linarith [hu.1]]
    ring
  let δ := (2*k-1-p)/2
  have hδ : 0<δ := by
    unfold δ
    rw [he]
    exact div_pos (div_pos (mul_pos (sub_pos.mpr hk.2) (sub_pos.mpr hu.2)) (sub_pos.mpr hu.1)) (by norm_num)
  apply perfect_signal_convergence_from_dissipation x m s η k c p u δ hη hδ
    ⟨hp0.le,hp1.le⟩ ⟨by linarith [hu.1],hu.2⟩ (by linarith [hu.1]) heq hstate hxd hmd
  · intro z hz hzz
    rw [hf,mul_zero]
  · intro z hz hzz
    unfold δ
    linarith

theorem perfect_lower_equilibrium_limit (x m : ℝ→ℝ) (s η k c l : ℝ)
    (hη : 0<η) (hl : 0<l ∧ l<1/2)
    (hk : 1<k ∧ k<1/(2*l)) (hf : l*(1-l)/2-c=0)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η k (x t) (m t)) t) :
    Tendsto x atTop (𝓝 (nullcline (1/2) k l)) ∧ Tendsto m atTop (𝓝 l) := by
  let p:=nullcline (1/2) k l
  have h2l : 0<2*l := by linarith [hl.1]
  have hp0 : 0<p := by
    unfold p nullcline
    apply div_pos_of_neg_of_neg _ (by linarith [hl.2])
    have hh := (lt_div_iff₀ h2l).mp hk.2
    nlinarith
  have hp1 : p<1 := by
    unfold p nullcline
    apply (div_lt_iff_of_neg (by linarith [hl.2] : l-1/2<0)).mpr
    nlinarith [mul_pos (show 0<k-1 by linarith [hk.1]) hl.1]
  have heq : activeB (1/2) k p l=0 := by rw [activeB_factor _ _ _ _ (by linarith [hl.2])]; simp [p]
  apply perfect_signal_convergence_from_dissipation x m s η k c p l (k-1) hη (by linarith [hk.1])
    ⟨hp0.le,hp1.le⟩ ⟨hl.1,by linarith [hl.2]⟩ (by linarith [hl.2]) heq hstate hxd hmd
  · intro z hz hzz
    rw [hf,mul_zero]
  · intro z hz hzz
    linarith

theorem perfect_root_zero_and_order (c : ℝ) (hc : 0<c ∧ c<1/8) :
    (0<rootL 1 c ∧ rootL 1 c<1/2) ∧ (1/2<rootU 1 c ∧ rootU 1 c<1) ∧
    rootL 1 c*(1-rootL 1 c)/2-c=0 ∧ rootU 1 c*(1-rootU 1 c)/2-c=0 := by
  have hH : c<height 1 := by norm_num [height]; linarith [hc.2]
  have hh := roots_order 1 c (by norm_num) (by norm_num) hc.1 hH
  have h0 := root_zero 1 c hH.le
  have hcenter : center 1=1/2 := by norm_num [center]
  have hheight : height 1=1/8 := by norm_num [height]
  have ha : leftThreshold 1=0 := by norm_num [leftThreshold]
  rw [ha,hcenter] at hh
  rw [hcenter,hheight] at h0
  unfold activeF at h0
  exact ⟨⟨hh.1,hh.2.1⟩,⟨hh.2.2.1,hh.2.2.2⟩,by nlinarith [h0.1],by nlinarith [h0.2]⟩

end
end ViramelisIV
#print axioms ViramelisIV.perfect_extinct_equilibrium_limit
#print axioms ViramelisIV.perfect_upper_equilibrium_limit
#print axioms ViramelisIV.perfect_lower_equilibrium_limit
#print axioms ViramelisIV.perfect_root_zero_and_order
