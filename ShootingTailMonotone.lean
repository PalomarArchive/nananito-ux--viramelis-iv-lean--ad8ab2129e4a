module
public import JointCriticalSeparationTiny
public import ShootingSign

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_tail_monotone_bounds (x m : ℝ→ℝ) (a b l H c k η S ε : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<shootingN a k ∧ shootingN a k<b)
    (hη : 0<η) (hf : activeF b H c l=0) (hS : 0<S)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a (shootingN a k))
    (hxd : ∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (shootingW b k x m t) t)
    (hw : ∀ t>0,0<shootingW b k x m t)
    (hmS : l<m S) (hxS : 1-x S<ε) :
    ∀ t≥S,1-x t<ε ∧ l<m t ∧ 0<shootingG b H c η (m t) := by
  have hmmono : StrictMonoOn m (Ioi (0:ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro t ht
      exact (hmd t ht.le).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hmd t ht.le).deriv]
      exact hw t ht
  have hmt (t : ℝ) (ht : S≤t) : l<m t :=
    lt_of_lt_of_le hmS (hmmono.monotoneOn hS (hS.trans_le ht) ht)
  have hg (t : ℝ) (ht : S≤t) : 0<shootingG b H c η (m t) := by
    have hh := hstate t (hS.le.trans ht)
    exact (shooting_g_sign b H c η (m t) l hb hη ⟨lt_of_lt_of_le ha.1 hh.2.1,lt_of_le_of_lt hh.2.2 hl.2⟩
      ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩ hf).2.1.mpr (hmt t ht)
  have hxmono : StrictMonoOn x (Ici S) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici S)
    · intro t ht
      exact (hxd t (hS.le.trans ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hxd t (hS.le.trans ht.le)).deriv]
      have hh := (hstate t (hS.le.trans ht.le)).1
      unfold X
      exact mul_pos (mul_pos hh.1 (sub_pos.mpr hh.2)) (hg t ht.le)
  intro t ht
  have hh:=hxmono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  exact ⟨by linarith,hmt t ht,hg t ht⟩

end
end ViramelisIV
#print axioms ViramelisIV.shooting_tail_monotone_bounds
