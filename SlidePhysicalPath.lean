module
public import DynamicsPath

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

def slidePath (xi c t : ℝ) : ℝ := 1/(1+((1-xi)/xi)*Real.exp (c*t))

theorem slide_path_state (xi c t : ℝ) (hx : 0<xi ∧ xi<1) :
    0<slidePath xi c t ∧ slidePath xi c t<1 := by
  have hp : 0<((1-xi)/xi)*Real.exp (c*t) := mul_pos (div_pos (sub_pos.mpr hx.2) hx.1) (Real.exp_pos _)
  unfold slidePath
  exact ⟨div_pos zero_lt_one (by linarith),(div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

theorem slide_path_initial (xi c : ℝ) (hx : 0<xi ∧ xi<1) : slidePath xi c 0=xi := by
  unfold slidePath
  rw [mul_zero,Real.exp_zero,mul_one]
  have h : 1+(1-xi)/xi=1/xi := by field_simp [hx.1.ne']; ring
  rw [h]; simp

theorem slide_path_derivative (xi c t : ℝ) (hx : 0<xi ∧ xi<1) :
    HasDerivAt (slidePath xi c) (X (slidePath xi c t)*(-c)) t := by
  let A:=(1-xi)/xi
  have hA : 0<A := div_pos (sub_pos.mpr hx.2) hx.1
  have hden : 0<1+A*Real.exp (c*t) := by linarith [mul_pos hA (Real.exp_pos (c*t))]
  have hh := ((((hasDerivAt_id t).const_mul c).exp.const_mul A).const_add 1).inv hden.ne'
  convert hh using 1
  · funext p; simp [slidePath,A,one_div]
  · change X (1/(1+A*Real.exp (c*t)))*(-c)=-(A*(Real.exp (c*t)*(c*1)))/(1+A*Real.exp (c*t))^2
    unfold X
    field_simp [hden.ne']
    ring

theorem slide_path_reaches (xi s c : ℝ)
    (hs : 0<s) (hsi : s<xi) (hxi : xi<1) (hc : 0<c) :
    ∃ T>0,slidePath xi c T=s ∧
      (∀ t∈Ico 0 T,s<slidePath xi c t) ∧ T=(logit xi-logit s)/c := by
  have hx : 0<xi ∧ xi<1 := ⟨lt_trans hs hsi,hxi⟩
  let A:=(1-xi)/xi
  let B:=(1-s)/s
  have hA : 0<A := div_pos (sub_pos.mpr hx.2) hx.1
  have hB : 0<B := div_pos (by linarith) hs
  have hBA : A<B := by
    unfold A B
    apply (div_lt_div_iff₀ hx.1 hs).mpr
    linarith
  let T:=Real.log (B/A)/c
  have hratio : 1<B/A := (lt_div_iff₀ hA).mpr (by simpa using hBA)
  have hT : 0<T := div_pos (Real.log_pos hratio) hc
  have hCT : c*T=Real.log (B/A) := by unfold T; field_simp [hc.ne']
  have hTe : Real.exp (c*T)=B/A := by rw [hCT,Real.exp_log (div_pos hB hA)]
  have hend : slidePath xi c T=s := by
    unfold slidePath
    change 1/(1+A*Real.exp (c*T))=s
    rw [hTe,mul_div_cancel₀ _ hA.ne']
    have hh : 1+B=1/s := by unfold B; field_simp [hs.ne']; ring
    rw [hh]; simp
  have htbound : ∀ t∈Ico 0 T,s<slidePath xi c t := by
    intro t ht
    rw [←hend]
    have he := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht.2 hc)
    have h1 := mul_lt_mul_of_pos_left he hA
    have hpos : 0<1+A*Real.exp (c*t) := by linarith [mul_pos hA (Real.exp_pos (c*t))]
    have hposT : 0<1+A*Real.exp (c*T) := by linarith [mul_pos hA (Real.exp_pos (c*T))]
    unfold slidePath
    change 1/(1+A*Real.exp (c*T))<1/(1+A*Real.exp (c*t))
    exact (div_lt_div_iff₀ hposT hpos).mpr (by linarith)
  have htime := sliding_time_exact (slidePath xi c) 0 T c hT hc
    (by
      intro t ht
      have hh := (slide_path_derivative xi c t hx).continuousAt
      have hlog : ContinuousAt logit (slidePath xi c t) := (logit_deriv (slidePath xi c t) (slide_path_state xi c t hx)).continuousAt
      exact ((hlog.comp hh).add (by fun_prop : ContinuousAt (fun z:ℝ=>c*z) t)).continuousWithinAt)
    (fun t _=>slide_path_state xi c t hx) (fun t _=>slide_path_derivative xi c t hx)
  rw [slide_path_initial xi c hx,hend,sub_zero] at htime
  exact ⟨T,hT,hend,htbound,htime⟩

end
end ViramelisIV
#print axioms ViramelisIV.slide_path_state
#print axioms ViramelisIV.slide_path_initial
#print axioms ViramelisIV.slide_path_derivative
#print axioms ViramelisIV.slide_path_reaches
