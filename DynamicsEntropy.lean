module
public import DynamicsPotential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


namespace ViramelisIV
noncomputable section

def binaryEntropyGap (p x : ℝ) : ℝ :=
  p*Real.log p+(1-p)*Real.log (1-p)-p*Real.log x-(1-p)*Real.log (1-x)

def logit (x : ℝ) : ℝ := Real.log x-Real.log (1-x)

def stripPotential (b r η m : ℝ) : ℝ :=
  (potentialA b r * Real.log m - potentialB b r * Real.log (1-m) +
    potentialC b r * Real.log (m-b))/(2*η)

theorem entropy_equals_relative_entropy (p x : ℝ) (hp : 0<p ∧ p<1) (hx : 0<x ∧ x<1) :
    binaryEntropyGap p x=p*Real.log (p/x)+(1-p)*Real.log ((1-p)/(1-x)) := by
  unfold binaryEntropyGap
  rw [Real.log_div hp.1.ne' hx.1.ne',Real.log_div (sub_ne_zero.mpr hp.2.ne') (sub_ne_zero.mpr hx.2.ne')]
  ring

theorem entropy_extinction (x : ℝ) : binaryEntropyGap 0 x = - Real.log (1-x) := by
  simp [binaryEntropyGap]

theorem entropy_fixation (x : ℝ) : binaryEntropyGap 1 x = - Real.log x := by
  simp [binaryEntropyGap]

theorem log_one_minus_deriv (x : ℝ) (hx : x≠1) :
    HasDerivAt (fun z : ℝ => Real.log (1-z)) (-1/(1-x)) x := by
  have hh : HasDerivAt (fun z : ℝ => 1-z) (-1) x := (hasDerivAt_id x).const_sub 1
  have h := (Real.hasDerivAt_log (sub_ne_zero.mpr (Ne.symm hx))).comp x hh
  convert h using 1
  · rfl
  · ring

theorem entropy_deriv (p x : ℝ) (hx : 0<x ∧ x<1) :
    HasDerivAt (binaryEntropyGap p) ((x-p)/X x) x := by
  have hl := Real.hasDerivAt_log hx.1.ne'
  have hr := log_one_minus_deriv x hx.2.ne
  have h := (((hl.const_mul p).const_sub (p*Real.log p+(1-p)*Real.log (1-p))).sub
    (hr.const_mul (1-p)))
  convert h using 1
  · funext z; rfl
  · unfold X
    field_simp [hx.1.ne',show 1-x≠0 by linarith [hx.2]]
    ring

theorem logit_deriv (x : ℝ) (hx : 0<x ∧ x<1) :
    HasDerivAt logit (1/X x) x := by
  have h := (Real.hasDerivAt_log hx.1.ne').sub (log_one_minus_deriv x hx.2.ne)
  convert h using 1
  · unfold logit; rfl
  · unfold X
    field_simp [hx.1.ne',show 1-x≠0 by linarith [hx.2]]
    ring

theorem logit_equals_log_ratio (x : ℝ) (hx : 0<x ∧ x<1) :
    logit x = Real.log (x/(1-x)) := by
  unfold logit
  rw [Real.log_div hx.1.ne' (sub_ne_zero.mpr hx.2.ne')]

theorem strip_potential_deriv (b H c η m r : ℝ)
    (hb : 0<b ∧ b<1) (hη : η≠0) (hm : 0<m ∧ m<1) (hmb : m≠b) :
    HasDerivAt (stripPotential b r η) (-(activeF b H c m-activeF b H c r)/(η*M m*(m-b))) m := by
  have h1 := (Real.hasDerivAt_log hm.1.ne').const_mul (potentialA b r)
  have h2 := (log_one_minus_deriv m hm.2.ne).const_mul (potentialB b r)
  have h3 := ((Real.hasDerivAt_log (sub_ne_zero.mpr hmb)).comp m ((hasDerivAt_id m).sub_const b)).const_mul (potentialC b r)
  have h := ((h1.sub h2).add h3).div_const (2*η)
  convert h using 1
  · funext z; rfl
  · have hm0 : M m≠0 := by unfold M; exact (mul_pos hm.1 (sub_pos.mpr hm.2)).ne'
    have hEq := potential_partial_fractions b r m hb.1.ne' hb.2.ne hm.1.ne' hm.2.ne hmb
    calc
      _ = (((m-b)^2-(r-b)^2)/(M m*(m-b)))/(2*η) := by
        unfold activeF
        field_simp [hη,hm0,sub_ne_zero.mpr hmb]
        ring
      _ = (potentialA b r/m + potentialB b r/(1-m) + potentialC b r/(m-b))/(2*η) := by rw [hEq]
      _ = _ := by ring

theorem entropy_derivative_along (x : ℝ → ℝ) (t p v : ℝ) (hx : 0<x t ∧ x t<1)
    (hxd : HasDerivAt x (X (x t)*v) t) :
    HasDerivAt (fun s => binaryEntropyGap p (x s)) ((x t-p)*v) t := by
  have h := (entropy_deriv p (x t) hx).comp t hxd
  convert h using 1 <;> try rfl
  have hX : X (x t)≠0 := by unfold X; exact (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  field_simp [hX]

theorem logit_derivative_along (x : ℝ → ℝ) (t v : ℝ) (hx : 0<x t ∧ x t<1)
    (hxd : HasDerivAt x (X (x t)*v) t) :
    HasDerivAt (fun s => logit (x s)) v t := by
  have h := (logit_deriv (x t) hx).comp t hxd
  convert h using 1 <;> try rfl
  have hX : X (x t)≠0 := by unfold X; exact (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  field_simp [hX]

def activeEnergy (b r p η : ℝ) (x m : ℝ) : ℝ :=
  binaryEntropyGap p x + stripPotential b r η m-stripPotential b r η r

theorem active_energy_derivative (x m : ℝ → ℝ) (t b H c k η p r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hx : 0<x t ∧ x t<1)
    (hm : 0<m t ∧ m t<1) (hmb : m t≠b)
    (hxd : HasDerivAt x (X (x t)*activeF b H c (m t)) t)
    (hmd : HasDerivAt m (η*M (m t)*activeB b k (x t) (m t)) t) :
    HasDerivAt (fun s => activeEnergy b r p η (x s) (m s))
      ((x t-p)*activeF b H c r +
        (nullcline b k (m t)-p)*(activeF b H c (m t)-activeF b H c r)) t := by
  have h1 := entropy_derivative_along x t p _ hx hxd
  have h2 := (strip_potential_deriv b H c η (m t) r hb hη.ne' hm hmb).comp t hmd
  have h := (h1.add h2).sub_const (stripPotential b r η r)
  convert h using 1 <;> try rfl
  have hm0 : M (m t)≠0 := by unfold M; exact (mul_pos hm.1 (sub_pos.mpr hm.2)).ne'
  rw [← active_lyapunov_algebra b H c k (x t) (m t) p r hmb]
  field_simp [hη.ne',hm0,sub_ne_zero.mpr hmb]
  ring

theorem active_energy_critical_derivative (x m : ℝ → ℝ) (t b H c k η r : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hx : 0<x t ∧ x t<1)
    (hm : 0<m t ∧ m t<1) (hmb : m t≠b) (hd : 1/2-k*b=0) (hf : activeF b H c r=0)
    (hxd : HasDerivAt x (X (x t)*activeF b H c (m t)) t)
    (hmd : HasDerivAt m (η*M (m t)*activeB b k (x t) (m t)) t) :
    HasDerivAt (fun s => activeEnergy b r k η (x s) (m s)) 0 t := by
  have h := active_energy_derivative x m t b H c k η k r hb hη hx hm hmb hxd hmd
  rw [nullcline_critical b k (m t) hmb hd,hf,sub_self,mul_zero,zero_mul,add_zero] at h
  exact h

theorem perfect_energy_derivative (x m : ℝ → ℝ) (t c k η p r : ℝ)
    (hη : 0<η) (hx : 0<x t ∧ x t<1) (hm : 0<m t ∧ m t<1)
    (hr : activeB (1/2) k p r=0)
    (hxd : HasDerivAt x (X (x t)*(m t*(1-m t)/2-c)) t)
    (hmd : HasDerivAt m (η*M (m t)*activeB (1/2) k (x t) (m t)) t) :
    HasDerivAt (fun s => binaryEntropyGap p (x s)+binaryEntropyGap r (m s)/η)
      ((x t-p)*(r*(1-r)/2-c)+((x t+p)/2-k)*(m t-r)^2) t := by
  have h1 := entropy_derivative_along x t p _ hx hxd
  have hmd' : HasDerivAt m (M (m t)*(η*activeB (1/2) k (x t) (m t))) t := by
    convert hmd using 1; ring
  have h2 := (entropy_derivative_along m t r _ hm hmd').div_const η
  have h := h1.add h2
  convert h using 1
  rw [← perfect_lyapunov_identity (x t) p (m t) r k c hr]
  field_simp [hη.ne']

theorem coordination_entropy_derivative (x y : ℝ → ℝ) (t γ cx cy : ℝ)
    (hg : 0<γ) (hx : 0<x t ∧ x t<1) (hy : 0<y t ∧ y t<1)
    (hxd : HasDerivAt x (X (x t)*(γ*y t-cx)) t)
    (hyd : HasDerivAt y (X (y t)*(γ*x t-cy)) t) :
    HasDerivAt (fun s => binaryEntropyGap (cx/γ) (y s) -
      binaryEntropyGap (cy/γ) (x s)) 0 t := by
  have h1 := entropy_derivative_along x t (cy/γ) _ hx hxd
  have h2 := entropy_derivative_along y t (cx/γ) _ hy hyd
  have h := h2.sub h1
  convert h using 1
  field_simp [hg.ne']
  ring

end
end ViramelisIV
#print axioms ViramelisIV.entropy_equals_relative_entropy
#print axioms ViramelisIV.entropy_extinction
#print axioms ViramelisIV.entropy_fixation
#print axioms ViramelisIV.log_one_minus_deriv
#print axioms ViramelisIV.entropy_deriv
#print axioms ViramelisIV.logit_deriv
#print axioms ViramelisIV.logit_equals_log_ratio
#print axioms ViramelisIV.strip_potential_deriv
#print axioms ViramelisIV.entropy_derivative_along
#print axioms ViramelisIV.logit_derivative_along
#print axioms ViramelisIV.active_energy_derivative
#print axioms ViramelisIV.active_energy_critical_derivative
#print axioms ViramelisIV.perfect_energy_derivative
#print axioms ViramelisIV.coordination_entropy_derivative
