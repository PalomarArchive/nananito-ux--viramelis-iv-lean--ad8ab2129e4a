module
public import DynamicsLogitLimit

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem derivative_abs_endpoint (m v : ℝ→ℝ) (s t C : ℝ)
    (hst : s<t) (hc : ContinuousOn m (Icc s t)) (hd : ∀ z∈Ioo s t, HasDerivAt m (v z) z)
    (hv : ∀ z∈Ioo s t, |v z|≤C) : |m t-m s|≤C*(t-s) := by
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope m v hst hc hd
  have hh := hv z hz
  rw [h,abs_div,abs_of_pos (sub_pos.mpr hst)] at hh
  exact (div_le_iff₀ (sub_pos.mpr hst)).mp hh

theorem path_antitone (f v : ℝ→ℝ) (s : ℝ)
    (hd : ∀ t≥s, HasDerivAt f (v t) t) (hv : ∀ t≥s, v t≤0)
    (a b : ℝ) (ha : s≤a) (hab : a≤b) : f b≤f a := by
  by_cases h : a=b
  · subst b; exact le_rfl
  · exact derivative_nonpositive_endpoint f v a b (lt_of_le_of_ne hab h)
      (fun z hz=>(hd z (le_trans ha hz.1)).continuousAt.continuousWithinAt)
      (fun z hz=>hd z (le_trans ha hz.1.le)) (fun z hz=>hv z (le_trans ha hz.1.le))

theorem path_monotone (f v : ℝ→ℝ) (s : ℝ)
    (hd : ∀ t≥s, HasDerivAt f (v t) t) (hv : ∀ t≥s, 0≤v t)
    (a b : ℝ) (ha : s≤a) (hab : a≤b) : f a≤f b := by
  have h := path_antitone (fun t=>-f t) (fun t=>-v t) s
    (fun t ht=>(hd t ht).neg) (fun t ht=>neg_nonpos.mpr (hv t ht)) a b ha hab
  linarith

theorem lyapunov_quadratic_convergence (m V m' V' : ℝ→ℝ)
    (s r δ C L : ℝ) (hδ : 0<δ) (hC : 0≤C)
    (hm : ∀ t≥s, HasDerivAt m (m' t) t) (hV : ∀ t≥s, HasDerivAt V (V' t) t)
    (hmb : ∀ t≥s, |m' t|≤C)
    (hVb : ∀ t≥s, L≤V t)
    (hdrop : ∀ t≥s, V' t≤ -δ*(m t-r)^2) :
    Tendsto m atTop (𝓝 r) := by
  have hanti : ∀ a b, s≤a → a≤b → V b≤V a :=
    fun a b ha hab => path_antitone V V' s hV
      (fun t ht=>by nlinarith [mul_nonneg hδ.le (sq_nonneg (m t-r)),hdrop t ht]) a b ha hab
  let S := V '' Ici s
  have hS : S.Nonempty := ⟨V s,⟨s,mem_Ici.mpr le_rfl,rfl⟩⟩
  have hSB : BddBelow S := ⟨L,by rintro _ ⟨t,ht,rfl⟩; exact hVb t ht⟩
  let c0 := sInf S
  have hinf : ∀ t≥s, c0≤V t := fun t ht=>csInf_le hSB ⟨t,ht,rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let τ := ε/(2*(C+1))
  have hτ : 0<τ := div_pos hε (by linarith)
  have hτC : C*τ≤ε/2 := by
    have hh : τ*(2*(C+1))=ε := div_mul_cancel₀ _ (by linarith : 2*(C+1)≠0)
    nlinarith
  let k := δ*(ε/2)^2
  have hk : 0<k := by unfold k; positivity
  have hgap : c0<c0+k*τ := by nlinarith [mul_pos hk hτ]
  obtain ⟨w,hw,hwt⟩ := exists_lt_of_csInf_lt hS hgap
  obtain ⟨T,hT,rfl⟩ := hw
  filter_upwards [eventually_ge_atTop T] with t ht
  have hts : s≤t := le_trans hT ht
  have hVt := hanti T t hT ht
  rw [Real.dist_eq]
  by_contra hn
  push Not at hn
  have haway : ∀ z∈Ioo t (t+τ), ε/2≤|m z-r| := by
    intro z hz
    have hh := derivative_abs_endpoint m m' t z C hz.1
      (fun u hu=>(hm u (le_trans hts hu.1)).continuousAt.continuousWithinAt)
      (fun u hu=>hm u (le_trans hts hu.1.le))
      (fun u hu=>hmb u (le_trans hts hu.1.le))
    have hh' : C*(z-t)≤C*τ := mul_le_mul_of_nonneg_left (by linarith [hz.2]) hC
    have habs : |m t-r|≤|m z-r|+|m z-m t| := by
      have hh := abs_add_le (m z-r) (m t-m z)
      rw [abs_sub_comm (m t) (m z),show m z-r+(m t-m z)=m t-r by ring] at hh
      exact hh
    linarith
  have hseg : V (t+τ)+k*(t+τ)≤V t+k*t := by
    apply derivative_nonpositive_endpoint (fun u=>V u+k*u) (fun u=>V' u+k) t (t+τ) (by linarith)
    · intro u hu
      exact ((hV u (le_trans hts hu.1)).add ((hasDerivAt_id u).const_mul k)).continuousAt.continuousWithinAt
    · intro u hu
      have hh := (hV u (le_trans hts hu.1.le)).add ((hasDerivAt_id u).const_mul k)
      convert hh using 1
      · rfl
      · ring
    · intro u hu
      have hh := hdrop u (le_trans hts hu.1.le)
      have hd' := haway u hu
      have hsquare : (ε/2)^2≤(m u-r)^2 := by
        have hsq := sq_abs (m u-r)
        nlinarith [mul_nonneg (show 0≤|m u-r|-ε/2 by linarith) (show 0≤|m u-r|+ε/2 by positivity)]
      have hh2 := mul_le_mul_of_nonneg_left hsquare hδ.le
      unfold k
      linarith
  have hh := hinf (t+τ) (by linarith)
  nlinarith

theorem entropy_nonnegative (p x : ℝ) (hp : 0≤p ∧ p≤1) (hx : 0<x ∧ x<1) :
    0≤binaryEntropyGap p x := by
  by_cases hp0 : p=0
  · rw [hp0,entropy_extinction]
    exact neg_nonneg.mpr (Real.log_nonpos (by linarith [hx.2]) (by linarith [hx.1]))
  by_cases hp1 : p=1
  · rw [hp1,entropy_fixation]
    exact neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
  by_cases hxp : x=p
  · rw [hxp,entropy_self_zero]
  · have h := entropy_strict_min p x ⟨lt_of_le_of_ne hp.1 (Ne.symm hp0),lt_of_le_of_ne hp.2 hp1⟩ hx hxp
    rw [entropy_self_zero] at h
    exact h.le

end
end ViramelisIV
#print axioms ViramelisIV.derivative_abs_endpoint
#print axioms ViramelisIV.path_antitone
#print axioms ViramelisIV.path_monotone
#print axioms ViramelisIV.lyapunov_quadratic_convergence
#print axioms ViramelisIV.entropy_nonnegative
