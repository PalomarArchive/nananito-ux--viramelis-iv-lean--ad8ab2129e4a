module
public import SaddleTailVariation
public import ShootingConnectionIntegrals

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem variational_jump_from_two_integrals_continuous (Dleft Dright f g : ℝ→ℝ) (s κ χ Ik Ic : ℝ)
    (hs : 0≤s) (h0 : Dleft 0=0)
    (hf : ∀ t≥0,IntervalIntegrable f volume 0 t)
    (hg : ∀ t≥0,IntervalIntegrable g volume 0 t)
    (hcont : ContinuousOn Dleft (Icc 0 s))
    (hleft : ∀ t∈Ioo 0 s,HasDerivAt Dleft (κ*f t-χ*g t) t)
    (hright : ∀ t≥s,HasDerivAt Dright (κ*f t-χ*g t) t)
    (hR : Tendsto Dright atTop (𝓝 0))
    (hIk : Tendsto (fun t=>∫ u in 0..t,f u) atTop (𝓝 Ik))
    (hIc : Tendsto (fun t=>∫ u in 0..t,g u) atTop (𝓝 Ic)) :
    Dleft s-Dright s=κ*Ik-χ*Ic := by
  let h:=fun t=>κ*f t-χ*g t
  have hh (t : ℝ) (ht : 0≤t) : IntervalIntegrable h volume 0 t := (hf t ht).const_mul κ |>.sub ((hg t ht).const_mul χ)
  have hL : (∫ u in 0..s,h u)=Dleft s-Dleft 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hcont hleft (hh s hs)
  have heq : ∀ t≥s,(∫ u in 0..t,h u)=Dleft s-Dright s+Dright t := by
    intro t ht
    have hst : IntervalIntegrable h volume s t := (hh s hs).symm.trans (hh t (le_trans hs ht))
    have hD : (∫ u in s..t,h u)=Dright t-Dright s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu=>hright u (by rw [uIcc_of_le ht] at hu; exact hu.1)) hst
    rw [←intervalIntegral.integral_add_adjacent_intervals (hh s hs) hst,hL,hD,h0]
    ring
  have hlimh : Tendsto (fun t=>∫ u in 0..t,h u) atTop (𝓝 (κ*Ik-χ*Ic)) := by
    have hlim := (hIk.const_mul κ).sub (hIc.const_mul χ)
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    unfold h
    rw [intervalIntegral.integral_sub ((hf t ht).const_mul κ) ((hg t ht).const_mul χ),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hlimr : Tendsto (fun t=>∫ u in 0..t,h u) atTop (𝓝 (Dleft s-Dright s)) := by
    have hh := hR.const_add (Dleft s-Dright s)
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop s] with t ht
    exact (heq t ht).symm
  exact tendsto_nhds_unique hlimr hlimh

end
end ViramelisIV
#print axioms ViramelisIV.variational_jump_from_two_integrals_continuous
