module
public import LocalPhysicalGraph
public import ScalarDifferenceNoCross
public import ClampedODE

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 1200000

theorem physical_graph_difference_sign (x m G : ℝ→ℝ) (s t b l n H c k η d : ℝ)
    (hst : s≤t) (hb : 0<b ∧ b<1) (hl : 0<l ∧ l<n ∧ n<b) (hη : 0<η)
    (hc : activeF b H c l=0)
    (hstate : ∀ z∈Icc s t,(0<x z ∧ x z<1) ∧ m z∈Icc l n ∧ 1-x z∈Ioo 0 d)
    (hxd : ∀ z∈Icc s t,HasDerivAt x (X (x z)*shootingG b H c η (m z)) z)
    (hmd : ∀ z∈Icc s t,HasDerivAt m (shootingW b k x m z) z)
    (hG : ∀ u∈Ioo 0 d,l<G u ∧ G u<n ∧ HasDerivAt G
      (-(shootingF b k (G u)-(1-u))/(X (1-u)*shootingG b H c η (G u))) u) :
    (G (1-x s)<m s → ∀ z∈Icc s t,G (1-x z)<m z) ∧
    (m s<G (1-x s) → ∀ z∈Icc s t,m z<G (1-x z)) := by
  let u:=fun z=>1-x z
  let D:=fun z=>m z-G (u z)
  let B:=fun z=>-(shootingF b k (G (u z))-x z)/(X (x z)*shootingG b H c η (G (u z)))
  have hGc (z : ℝ) (hz : z∈Icc s t) : ContinuousAt (fun z=>G (u z)) z :=
    ((hG (u z) (hstate z hz).2.2).2.2.continuousAt).comp ((hxd z hz).const_sub 1).continuousAt
  have hX0 (z : ℝ) (hz : z∈Icc s t) : X (x z)≠0 := by
    unfold X
    exact (mul_pos (hstate z hz).1.1 (sub_pos.mpr (hstate z hz).1.2)).ne'
  have hg (z : ℝ) (hz : z∈Icc s t) : 0<shootingG b H c η (G (u z)) := by
    have hh := hG (u z) (hstate z hz).2.2
    exact (shooting_g_sign b H c η (G (u z)) l hb hη ⟨lt_trans hl.1 hh.1,lt_trans hh.2.1 hl.2.2⟩
      ⟨hl.1,lt_trans hl.2.1 hl.2.2⟩ hc).2.1.mpr hh.1
  have hBc : ContinuousOn (fun z=>|B z|) (Icc s t) := by
    intro z hz
    have hh := hG (u z) (hstate z hz).2.2
    have hxC := (hxd z hz).continuousAt
    have hF : ContinuousAt (fun t=>shootingF b k (G (u t))) z :=
      ContinuousAt.comp (f:=fun t=>G (u t)) (g:=shootingF b k) (shootingF_derivative b k (G (u z)) (lt_trans hh.2.1 hl.2.2).ne).continuousAt (hGc z hz)
    have hG' : ContinuousAt (fun t=>shootingG b H c η (G (u t))) z :=
      ContinuousAt.comp (f:=fun t=>G (u t)) (g:=shootingG b H c η) (shootingG_height_differentiable b H c η (G (u z)) hb
      ⟨lt_trans hl.1 hh.1,lt_trans hh.2.1 hl.2.2⟩ hη).continuousAt (hGc z hz)
    have hX : ContinuousAt (fun z=>X (x z)) z := by unfold X; fun_prop
    have hden : ContinuousAt (fun t=>X (x t)*shootingG b H c η (G (u t))) z := hX.mul hG'
    have hnum : ContinuousAt (fun t=>-(shootingF b k (G (u t))-x t)) z := (hF.sub hxC).neg
    have hb' : ContinuousAt B z := hnum.div hden (mul_ne_zero (hX0 z hz) (hg z hz).ne')
    exact hb'.abs.continuousWithinAt
  obtain ⟨K0,hK0⟩ := (isCompact_Icc.image_of_continuousOn hBc).bddAbove
  let C0:=max K0 0
  have hC0 : 0≤C0 := le_max_right _ _
  have hbB (z : ℝ) (hz : z∈Icc s t) : |B z|≤C0 := le_trans (hK0 ⟨z,hz,rfl⟩) (le_max_left _ _)
  obtain ⟨K,_,hLip,_⟩ := clampRect_extension (shootingVector b H c k η) l n hl.2.1.le
    (shootingVector_contDiffOn b H c k η l n hb hl.1 hl.2.2 hη)
  have hD (z : ℝ) (hz : z∈Icc s t) : ∃ v,HasDerivAt D v z ∧ |v|≤((K:ℝ)*(1+C0))*|D z| := by
    have hz' := hstate z hz
    have hG' := hG (u z) hz'.2.2
    have hGd : HasDerivAt G (B z) (u z) := by
      convert hG'.2.2 using 1
      unfold B u
      rw [sub_sub_cancel]
    have hDd := (hmd z hz).sub (hGd.comp z ((hxd z hz).const_sub 1))
    let Q:=X (x z)*shootingG b H c η (m z)-X (x z)*shootingG b H c η (G (u z))
    let P:=shootingF b k (m z)-shootingF b k (G (u z))
    have hZero : shootingF b k (G (u z))-x z+B z*(X (x z)*shootingG b H c η (G (u z)))=0 := by
      unfold B
      field_simp [hX0 z hz,(hg z hz).ne']
      ring
    refine ⟨P+B z*Q,?_,?_⟩
    · convert hDd using 1
      · rfl
      · unfold P Q shootingW
        linarith only [hZero]
    · have hL := hLip.dist_le_mul (x z,m z) (x z,G (u z))
      rw [Function.comp_apply,Function.comp_apply,clampRect_eq l n _ ⟨⟨hz'.1.1.le,hz'.1.2.le⟩,hz'.2.1⟩,
        clampRect_eq l n _ ⟨⟨hz'.1.1.le,hz'.1.2.le⟩,⟨hG'.1.le,hG'.2.1.le⟩⟩] at hL
      simp only [shootingVector,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,max_eq_right (abs_nonneg (m z-G (u z))),max_le_iff] at hL
      have hP : |P|≤(K:ℝ)*|D z| := by unfold P D; convert hL.2 using 1; congr 1; ring
      have hQ : |Q|≤(K:ℝ)*|D z| := hL.1
      calc |P+B z*Q|≤|P|+|B z*Q| := abs_add_le _ _
        _ ≤ (K:ℝ)*|D z|+C0*((K:ℝ)*|D z|) := by
          rw [abs_mul]
          exact add_le_add hP (mul_le_mul (hbB z hz) hQ (abs_nonneg _) hC0)
        _ = (K:ℝ)*(1+C0)*|D z| := by ring
  have hp := scalar_difference_preserves_sign D s t ((K:ℝ)*(1+C0)) hst (by positivity) hD
  constructor
  · intro hs z hz
    exact sub_pos.mp (hp.1 (sub_pos.mpr hs) z hz)
  · intro hs z hz
    exact sub_neg.mp (hp.2 (sub_neg.mpr hs) z hz)

end
end ViramelisIV
#print axioms ViramelisIV.physical_graph_difference_sign
