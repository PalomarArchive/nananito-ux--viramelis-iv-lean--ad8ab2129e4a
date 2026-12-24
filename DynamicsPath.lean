module
public import DynamicsEntropy

@[expose] public section


open Set
namespace ViramelisIV
noncomputable section

theorem derivative_zero_endpoint_eq (f : ℝ → ℝ) (s t : ℝ) (hst : s<t)
    (hc : ContinuousOn f (Icc s t)) (hd : ∀ z ∈ Ioo s t, HasDerivAt f 0 z) :
    f t=f s := by
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f (fun _=>0) hst hc hd
  have hh : t-s≠0 := sub_ne_zero.mpr hst.ne'
  field_simp [hh] at h
  linarith

theorem derivative_nonpositive_endpoint (f v : ℝ → ℝ) (s t : ℝ) (hst : s<t)
    (hc : ContinuousOn f (Icc s t)) (hd : ∀ z ∈ Ioo s t, HasDerivAt f (v z) z)
    (hv : ∀ z ∈ Ioo s t, v z≤0) : f t≤f s := by
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f v hst hc hd
  have hv' := hv z hz
  rw [h] at hv'
  have hh := (div_le_iff₀ (sub_pos.mpr hst)).mp hv'
  linarith

theorem derivative_positive_endpoint (f v : ℝ → ℝ) (s t : ℝ) (hst : s<t)
    (hc : ContinuousOn f (Icc s t)) (hd : ∀ z ∈ Ioo s t, HasDerivAt f (v z) z)
    (hv : ∀ z ∈ Ioo s t, 0<v z) : f s<f t := by
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f v hst hc hd
  have hv' := hv z hz
  rw [h] at hv'
  have hh := (lt_div_iff₀ (sub_pos.mpr hst)).mp hv'
  linarith

theorem derivative_negative_endpoint (f v : ℝ → ℝ) (s t : ℝ) (hst : s<t)
    (hc : ContinuousOn f (Icc s t)) (hd : ∀ z ∈ Ioo s t, HasDerivAt f (v z) z)
    (hv : ∀ z ∈ Ioo s t, v z<0) : f t<f s := by
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f v hst hc hd
  have hv' := hv z hz
  rw [h] at hv'
  have hh := (div_lt_iff₀ (sub_pos.mpr hst)).mp hv'
  linarith

theorem entropy_strict_min (p x : ℝ) (hp : 0<p ∧ p<1) (hx : 0<x ∧ x<1) (hne : x≠p) :
    binaryEntropyGap p p < binaryEntropyGap p x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont : ContinuousOn (binaryEntropyGap p) (Icc x p) := by
      intro z hz
      exact (entropy_deriv p z ⟨by linarith [hz.1,hx.1],by linarith [hz.2,hp.2]⟩).continuousAt.continuousWithinAt
    apply derivative_negative_endpoint (binaryEntropyGap p) (fun z => (z-p)/X z) x p hlt hcont
    · intro z hz
      exact entropy_deriv p z ⟨by linarith [hz.1,hx.1],by linarith [hz.2,hp.2]⟩
    · intro z hz
      have hX : 0<X z := by unfold X; exact mul_pos (by linarith [hz.1,hx.1]) (by linarith [hz.2,hp.2])
      exact div_neg_of_neg_of_pos (by linarith [hz.2]) hX
  · have hcont : ContinuousOn (binaryEntropyGap p) (Icc p x) := by
      intro z hz
      exact (entropy_deriv p z ⟨by linarith [hz.1,hp.1],by linarith [hz.2,hx.2]⟩).continuousAt.continuousWithinAt
    apply derivative_positive_endpoint (binaryEntropyGap p) (fun z=> (z-p)/X z) p x hgt hcont
    · intro z hz
      exact entropy_deriv p z ⟨by linarith [hz.1,hp.1],by linarith [hz.2,hx.2]⟩
    · intro z hz
      have hX : 0<X z := by unfold X; exact mul_pos (by linarith [hz.1,hp.1]) (by linarith [hz.2,hx.2])
      exact div_pos (by linarith [hz.1]) hX

theorem entropy_self_zero (p : ℝ) : binaryEntropyGap p p=0 := by unfold binaryEntropyGap; ring

theorem strip_potential_strict_min (b H c η m r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hm : 0<m ∧ m<1) (hr : 0<r ∧ r<1)
    (hstrip : (b<m ∧ b<r) ∨ (m<b ∧ r<b)) (hne : m≠r) :
    stripPotential b r η r < stripPotential b r η m := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : ∀ z ∈ Icc m r, (b<z ∧ b<r) ∨ (z<b ∧ r<b) := by
      intro z hz
      rcases hstrip with h|h
      · exact Or.inl ⟨by linarith [h.1,hz.1],h.2⟩
      · exact Or.inr ⟨by linarith [h.2,hz.2],h.2⟩
    have hh : ∀ z ∈ Icc m r, HasDerivAt (stripPotential b r η)
          (-(activeF b H c z-activeF b H c r)/(η*M z*(z-b))) z := by
      intro z hz
      have hz0 : 0<z ∧ z<1 := ⟨by linarith [hm.1,hz.1],by linarith [hr.2,hz.2]⟩
      have hzb : z≠b := by rcases hs z hz with h|h <;> linarith [h.1]
      exact strip_potential_deriv b H c η z r hb hη.ne' hz0 hzb
    apply derivative_negative_endpoint (stripPotential b r η) (fun z=> -(activeF b H c z-activeF b H c r)/(η*M z*(z-b))) m r hlt
    · exact fun z hz => (hh z hz).continuousAt.continuousWithinAt
    · exact fun z hz => hh z ⟨hz.1.le,hz.2.le⟩
    · intro z hz
      have hz0 : 0<z ∧ z<1 := ⟨by linarith [hm.1,hz.1],by linarith [hr.2,hz.2]⟩
      exact (potential_slope_sign b H c η z r hη hz0 (hs z ⟨hz.1.le,hz.2.le⟩)).1.mpr hz.2
  · have hs : ∀ z ∈ Icc r m, (b<z ∧ b<r) ∨ (z<b ∧ r<b) := by
      intro z hz
      rcases hstrip with h|h
      · exact Or.inl ⟨by linarith [h.2,hz.1],h.2⟩
      · exact Or.inr ⟨by linarith [h.1,hz.2],h.2⟩
    have hh : ∀ z ∈ Icc r m, HasDerivAt (stripPotential b r η)
          (-(activeF b H c z-activeF b H c r)/(η*M z*(z-b))) z := by
      intro z hz
      have hz0 : 0<z ∧ z<1 := ⟨by linarith [hr.1,hz.1],by linarith [hm.2,hz.2]⟩
      have hzb : z≠b := by rcases hs z hz with h|h <;> linarith [h.1]
      exact strip_potential_deriv b H c η z r hb hη.ne' hz0 hzb
    apply derivative_positive_endpoint (stripPotential b r η) (fun z=> -(activeF b H c z-activeF b H c r)/(η*M z*(z-b))) r m hgt
    · exact fun z hz => (hh z hz).continuousAt.continuousWithinAt
    · exact fun z hz => hh z ⟨hz.1.le,hz.2.le⟩
    · intro z hz
      have hz0 : 0<z ∧ z<1 := ⟨by linarith [hr.1,hz.1],by linarith [hm.2,hz.2]⟩
      exact (potential_slope_sign b H c η z r hη hz0 (hs z ⟨hz.1.le,hz.2.le⟩)).2.mpr hz.1

theorem critical_energy_conserved (x m : ℝ → ℝ) (s t b H c k η r : ℝ)
    (hst : s<t) (hb : 0<b ∧ b<1) (hη : 0<η) (hd : 1/2-k*b=0) (hf : activeF b H c r=0)
    (hc : ContinuousOn (fun z => activeEnergy b r k η (x z) (m z)) (Icc s t))
    (hstate : ∀ z ∈ Ioo s t, (0<x z ∧ x z<1) ∧ (0<m z ∧ m z<1) ∧ m z≠b)
    (hxd : ∀ z ∈ Ioo s t, HasDerivAt x (X (x z)*activeF b H c (m z)) z)
    (hmd : ∀ z ∈ Ioo s t, HasDerivAt m (η*M (m z)*activeB b k (x z) (m z)) z) :
    activeEnergy b r k η (x t) (m t) = activeEnergy b r k η (x s) (m s) := by
  apply derivative_zero_endpoint_eq _ s t hst hc
  intro z hz
  have hh := hstate z hz
  exact active_energy_critical_derivative x m z b H c k η r hb hη hh.1 hh.2.1 hh.2.2 hd hf (hxd z hz) (hmd z hz)

theorem coordination_invariant (x y : ℝ → ℝ) (s t γ cx cy : ℝ)
    (hst : s<t) (hg : 0<γ)
    (hc : ContinuousOn (fun z => binaryEntropyGap (cx/γ) (y z)-binaryEntropyGap (cy/γ) (x z)) (Icc s t))
    (hstate : ∀ z ∈ Ioo s t, (0<x z ∧ x z<1) ∧ (0<y z ∧ y z<1))
    (hxd : ∀ z ∈ Ioo s t, HasDerivAt x (X (x z)*(γ*y z-cx)) z)
    (hyd : ∀ z ∈ Ioo s t, HasDerivAt y (X (y z)*(γ*x z-cy)) z) :
    binaryEntropyGap (cx/γ) (y t)-binaryEntropyGap (cy/γ) (x t) =
    binaryEntropyGap (cx/γ) (y s)-binaryEntropyGap (cy/γ) (x s) := by
  apply derivative_zero_endpoint_eq _ s t hst hc
  intro z hz
  exact coordination_entropy_derivative x y z γ cx cy hg (hstate z hz).1 (hstate z hz).2 (hxd z hz) (hyd z hz)

theorem sliding_time_exact (x : ℝ → ℝ) (s t c : ℝ)
    (hst : s<t) (hc : 0<c)
    (hcont : ContinuousOn (fun z => logit (x z)+c*z) (Icc s t))
    (hstate : ∀ z ∈ Ioo s t, 0<x z ∧ x z<1)
    (hxd : ∀ z ∈ Ioo s t, HasDerivAt x (X (x z)*(-c)) z) :
    t-s=(logit (x s)-logit (x t))/c := by
  have h := derivative_zero_endpoint_eq (fun z => logit (x z)+c*z) s t hst hcont (by
    intro z hz
    have hh := (logit_derivative_along x z (-c) (hstate z hz) (hxd z hz)).add ((hasDerivAt_id z).const_mul c)
    convert hh using 1
    · rfl
    · ring)
  apply (eq_div_iff hc.ne').mpr
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.derivative_zero_endpoint_eq
#print axioms ViramelisIV.derivative_nonpositive_endpoint
#print axioms ViramelisIV.derivative_positive_endpoint
#print axioms ViramelisIV.derivative_negative_endpoint
#print axioms ViramelisIV.entropy_strict_min
#print axioms ViramelisIV.entropy_self_zero
#print axioms ViramelisIV.strip_potential_strict_min
#print axioms ViramelisIV.critical_energy_conserved
#print axioms ViramelisIV.coordination_invariant
#print axioms ViramelisIV.sliding_time_exact
