module
public import ACCenterCriticalConstraint

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

def criticalHeightEnergy (b k η x m:ℝ) : ℝ :=
  binaryEntropyGap k x+binaryEntropyGap b m/(2*η)

theorem critical_height_energy_dissipation (a b H k x m B:ℝ)
    (hab:2*b=1+a) (ha:a<b) (hH:H=(1-b)^2/2) (hk:0≤k) (hd:1/2-k*b=0) (hx:0≤x)
    (hB:fullFilippovNormal a b k x m B) :
    (x-k)*fullF a H m+(m-b)*B/2≤0 := by
  have hActive : activeB b k x m=(m-b)*(x-k) := by
    unfold activeB
    nlinarith
  rcases lt_trichotomy m a with h|h|h
  · rw [hB.1 h,fullF_inactive a H m h.le]
    have hInactive:inactiveB k m=k*(b-m) := by unfold inactiveB; nlinarith
    rw [hInactive]
    have hsq: (1-b)^2≤(m-b)^2 := by
      have h1:0≤b-m := by linarith
      have h2:1-b≤b-m := by linarith
      by_cases h3:0≤1-b
      · nlinarith [mul_le_mul h2 h2 h3 h1]
      · -- since a<b implies b<1
        exfalso
        linarith
    have hh:H≤(m-b)^2/2 := by linarith
    have hH0:0≤H := by rw [hH]; positivity
    nlinarith [mul_nonneg hx hH0,mul_nonneg hk (sub_nonneg.mpr hh)]
  · have hh:=hB.2.2 h
    rw [fullF_active a b H H m hab hH h.ge]
    unfold activeF
    have h1 := mul_le_mul_of_nonpos_left hh.1 (show m-b≤0 by linarith)
    rw [hActive] at h1
    nlinarith
  · rw [hB.2.1 h,hActive,fullF_active a b H H m hab hH h.le]
    unfold activeF
    ring_nf
    linarith

theorem ac_critical_height_energy_nonincreasing (a b H k η s:ℝ) (x m B:ℝ→ℝ)
    (hab:2*b=1+a) (ha:a<b) (hH:H=(1-b)^2/2) (hk:0≤k) (hd:1/2-k*b=0) (hη:0<η)
    (hsol:interiorACFilippovAfter a b H k η s x m B) :
    ∀ T≥s,criticalHeightEnergy b k η (x T) (m T)≤criticalHeightEnergy b k η (x s) (m s) := by
  intro T hT
  obtain ⟨hxAc,hmAc,hder⟩:=hsol.2 T hT
  let V:=fun t=>criticalHeightEnergy b k η (x t) (m t)
  have h1:=ac_entropy_composition x s T k hT hxAc (fun t ht=>(hsol.1 t ht.1).1)
  have h2:=ac_entropy_composition m s T b hT hmAc (fun t ht=>(hsol.1 t ht.1).2)
  have hC : AbsolutelyContinuousOnInterval (fun _ : ℝ=>(1/(2*η))) s T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact contDiff_const.contDiffOn
  have hV : AbsolutelyContinuousOnInterval V s T := by
    unfold V criticalHeightEnergy
    simp_rw [div_eq_mul_inv,←one_div]
    exact h1.fun_add (h2.fun_mul hC)
  have hder' : ∀ᵐ t ∂volume,t∈Icc s T → deriv V t≤0 := by
    filter_upwards [hder] with t ht
    intro ht'
    obtain ⟨hxd,hmd,hB⟩:=ht ht'
    have hst:=hsol.1 t ht'.1
    have hmd' : HasDerivAt m (X (m t)*(η*B t)) t := by
      convert hmd using 1
      unfold X M
      ring
    have hxD:=entropy_derivative_along x t k _ hst.1 hxd
    have hmD:=entropy_derivative_along m t b _ hst.2 hmd'
    have hVD : HasDerivAt V ((x t-k)*fullF a H (m t)+(m t-b)*B t/2) t := by
      convert hxD.add (hmD.div_const (2*η)) using 1
      · funext u
        rfl
      · field_simp [hη.ne']
    rw [hVD.deriv]
    exact critical_height_energy_dissipation a b H k (x t) (m t) (B t) hab ha hH hk hd hst.1.1.le hB
  exact ac_nonincreasing_endpoint V s T hT hV hder'

theorem ac_critical_height_x_not_zero (a b H k η s:ℝ) (x m B:ℝ→ℝ)
    (hab:2*b=1+a) (ha:a<b) (hb:0≤b ∧ b≤1) (hH:H=(1-b)^2/2)
    (hk:0<k ∧ k≤1) (hd:1/2-k*b=0) (hη:0<η)
    (hsol:interiorACFilippovAfter a b H k η s x m B) :
    ¬ Tendsto x atTop (𝓝 0) := by
  intro hx
  let V:=criticalHeightEnergy b k η (x s) (m s)
  let C:=k*Real.log k+(1-k)*Real.log (1-k)
  let d:=Real.exp ((C-V-1)/k)
  have hdpos : 0<d := Real.exp_pos _
  obtain ⟨T,hT⟩:=eventually_atTop.mp ((tendsto_order.mp hx).2 d hdpos)
  let t:=max s T
  have hts:s≤t := le_max_left _ _
  have hxlt:x t<d := hT t (le_max_right _ _)
  have hst:=hsol.1 t hts
  have hlog := Real.log_lt_log hst.1.1 hxlt
  unfold d at hlog
  rw [Real.log_exp] at hlog
  have hlog':k*Real.log (x t)<C-V-1 := by
    have hh := (lt_div_iff₀ hk.1).mp hlog
    linarith
  have hlogn : Real.log (1-x t)≤0 := Real.log_nonpos (by linarith [hst.1.2]) (by linarith [hst.1.1])
  have hprod:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk.2) hlogn
  have hxb : binaryEntropyGap k (x t)>V := by
    change C-k*Real.log (x t)-(1-k)*Real.log (1-x t)>V
    linarith
  have hmb := entropy_nonnegative b (m t) hb hst.2
  have hV:=ac_critical_height_energy_nonincreasing a b H k η s x m B hab ha hH hk.1.le hd hη hsol t hts
  unfold criticalHeightEnergy at hV
  change _≤V at hV
  linarith [div_nonneg hmb (show 0≤2*η by positivity)]

end
end ViramelisIV
#print axioms ViramelisIV.critical_height_energy_dissipation
#print axioms ViramelisIV.ac_critical_height_energy_nonincreasing
#print axioms ViramelisIV.ac_critical_height_x_not_zero
