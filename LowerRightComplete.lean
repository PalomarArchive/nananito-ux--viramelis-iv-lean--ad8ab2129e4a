module
public import RightWallGeneral
public import RightHighExtinction
public import InactiveEntry
public import RightStripInvariant

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem lower_full_right_trajectory (x m Bval : ℝ→ℝ) (s q η k c : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc0 : 0<c) (hH : c<height q)
    (hη : 0<η) (hk : 1/(2*center q)<k)
    (hcx : Continuous x) (hcm : Continuous m) (hs : m s<center q)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (X (x t)*fullF (leftThreshold q) c (m t)) t)
    (hmd : ∀ t≥s,HasDerivWithinAt m (η*M (m t)*Bval t) (Ioi t) t)
    (hbelow : ∀ t≥s,m t<leftThreshold q → Bval t=inactiveB k (m t))
    (habove : ∀ t≥s,leftThreshold q<m t → Bval t=activeB (center q) k (x t) (m t))
    (hwall : ∀ t≥s,m t=leftThreshold q →
      activeB (center q) k (x t) (m t)≤Bval t ∧ Bval t≤ inactiveB k (m t))
    (hsliding : k<1/(2*leftThreshold q) → ∀ t≥s,m t=leftThreshold q →
      Bval t=activeB (center q) k (x t) (m t) ∨ (Bval t=0 ∧ activeB (center q) k (x t) (m t)≤0)) :
    (k<1/(2*rootL q c) → Tendsto x atTop (𝓝 (nullcline (center q) k (rootL q c))) ∧ Tendsto m atTop (𝓝 (rootL q c))) ∧
    (1/(2*rootL q c)≤k → Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k)))) := by
  let a:=leftThreshold q
  let b:=center q
  let H:=height q
  let v:=fun t=>η*M (m t)*Bval t
  have ha0 : 0<a := by unfold a leftThreshold; linarith
  have hab : a<b := by unfold a b leftThreshold center; linarith
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have hrel : 2*b=1+a := by unfold a b center leftThreshold; ring
  have hHrel : H=(1-b)^2/2 := by unfold H b height center; ring
  have hChain := exact_threshold_chain q c hq hq1 hc0 hH
  obtain ⟨hk1,hd,hp,hf⟩ := active_lower_thresholds q c k hq hq1 hc0 hH hk
  have hactive : ∀ t≥s,a<m t → v t=activeMVel b η k (x t) (m t) := by
    intro t ht hma
    simp only [v,activeMVel,habove t ht hma,b]
  have hInv : ∀ t≥s,m t<b := right_lower_strip_invariant x m v s a b η k hab hb hη hd hcx hcm hs hmd hactive
  have htail (hkA : k<1/(2*a)) : ∃ T≥s,∀ t≥T,a≤m t := by
    apply inactive_eventually_active_or_wall m v s a η k ⟨ha0,lt_trans hab hb.2⟩ hη (by linarith) hkA hcm
      (fun t ht=>(hstate t ht).2) hmd
    intro t ht hm
    simp only [v,hbelow t ht hm]
  have hgeneral (r : ℝ) (har : a<r) (hrb : r<b) (hkA : k<1/(2*a))
      (hp' : 0≤nullcline b k r ∧ nullcline b k r≤1)
      (hterm : ∀ z,0<z → z<1 → (z-nullcline b k r)*activeF b H c r≤0) :
      Tendsto x atTop (𝓝 (nullcline b k r)) ∧ Tendsto m atTop (𝓝 r) := by
    obtain ⟨T,hT,hTa⟩ := htail hkA
    have hs' (t : ℝ) (ht : T≤t) : s≤t := le_trans hT ht
    apply lower_wall_right_convergence_general x m v T a b H c k η r hb hη ⟨ha0,har⟩ hrb hd hp'
      (fun t ht=>⟨(hstate t (hs' t ht)).1,hTa t ht,hInv t (hs' t ht)⟩) hcx hcm
      (by intro t ht; have h := hxd t (hs' t ht); rw [fullF_active a b H c (m t) hrel hHrel (hTa t ht)] at h; exact h)
      (fun t ht=>hmd t (hs' t ht)) (fun t ht h=>hactive t (hs' t ht) h) _ hterm
    intro t ht he
    rcases hsliding hkA t (hs' t ht) he with h|h
    · left; simp only [v,activeMVel,h,b]
    · right; exact ⟨by simp [v,h.1],by simpa only [he] using h.2⟩
  constructor
  · intro hk2
    have hro := roots_order q c hq hq1.le hc0 hH
    exact hgeneral (rootL q c) hro.1 hro.2.1 (lt_trans hk2 hChain.2.2.2.2.2)
      ⟨(hp hk2).1.le,(hp hk2).2.le⟩ (by intro z hz hzz; rw [(root_zero q c hH.le).1,mul_zero])
  · intro hk2
    by_cases hkA : k<1/(2*a)
    · let r := 1/(2*k)
      have hkP : 0<2*k := by linarith
      have har : a<r := (lt_div_iff₀ hkP).mpr (by have h := (lt_div_iff₀ (show 0<2*a by linarith)).mp hkA; nlinarith)
      have hrb : r<b := (div_lt_iff₀ hkP).mpr (by nlinarith)
      have hp0 : nullcline b k r=0 := by
        unfold r nullcline
        have h : k*(1/(2*k))=1/2 := by field_simp [show k≠0 by linarith]
        rw [h,sub_self,zero_div]
      have h := hgeneral r har hrb hkA (by rw [hp0]; norm_num) (by
        intro z hz hzz
        rw [hp0,sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hz.le (hf hk2))
      rw [hp0] at h
      exact h
    · apply lower_high_cost_right_extinction x m Bval s a b η k c ⟨ha0,hab⟩ hb.2 hη (le_of_not_gt hkA) hc0
        (fun t ht=>⟨(hstate t ht).1,(hstate t ht).2.1,hInv t ht⟩) hxd hcm hmd
      intro t ht
      refine ⟨hbelow t ht,?_⟩
      intro hma
      rcases hma.eq_or_lt with he|hl
      · exact hwall t ht he.symm
      · rw [habove t ht hl]
        refine ⟨le_rfl,?_⟩
        unfold activeB inactiveB
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (hstate t ht).1.1.le (sub_nonpos.mpr (hInv t ht).le)]

end
end ViramelisIV
#print axioms ViramelisIV.lower_full_right_trajectory
