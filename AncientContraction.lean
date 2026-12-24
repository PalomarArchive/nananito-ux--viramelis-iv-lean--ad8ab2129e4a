module
public import ShootingUnstableLinear
public import GlobalODE

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ancient_contraction_bound (y z : ℝ→ℝ) (s t β C : ℝ)
    (hst : s≤t) (_hβ : 0<β) (_hC : 0≤C)
    (hstart : (y s-z s)^2≤C)
    (hc : ContinuousOn (fun u=>(y u-z u)^2) (Icc s t))
    (hder : ∀ u∈Icc s t,∃ v,HasDerivAt (fun w=>(y w-z w)^2) v u ∧ v≤ -2*β*(y u-z u)^2) :
    (y t-z t)^2≤C*Real.exp (-2*β*(t-s)) := by
  let d:=fun u=>(y u-z u)^2
  let p:=fun u=>Real.exp (2*β*(u-s))*d u
  have hp : ContinuousOn p (Icc s t) := (by fun_prop : Continuous (fun u=>Real.exp (2*β*(u-s)))).continuousOn.mul hc
  have hd : ∀ u∈Ioo s t,∃ v≤0,HasDerivAt p v u := by
    intro u hu
    obtain ⟨v,hv,hvle⟩ := hder u (Ioo_subset_Icc_self hu)
    have hExp : HasDerivAt (fun z=>Real.exp (2*β*(z-s))) (Real.exp (2*β*(u-s))*(2*β)) u := by
      convert (((hasDerivAt_id u).sub_const s).const_mul (2*β)).exp using 1
      · rfl
      · simp only [id_eq,mul_one]
    have hh := hExp.mul hv
    refine ⟨Real.exp (2*β*(u-s))*(2*β)*d u+Real.exp (2*β*(u-s))*v,?_,hh⟩
    have he := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (2*β*(u-s))).le
      (show 2*β*d u+v≤0 by unfold d; linarith)
    nlinarith only [he]
  have hpt : p t≤p s := by
    rcases eq_or_lt_of_le hst with e|e
    · rw [e]
    · have h' := antitoneOn_of_hasDerivWithinAt_nonpos (f':=deriv p) (convex_Icc s t) hp
        (fun u hu=>by
          rw [interior_Icc] at hu
          obtain ⟨v,hv,hvd⟩ := hd u hu
          rw [hvd.deriv]; exact hvd.hasDerivWithinAt)
        (fun u hu=>by
          rw [interior_Icc] at hu
          obtain ⟨v,hv,hvd⟩ := hd u hu
          rwa [hvd.deriv])
      exact h' ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst
  have hs0 : p s=d s := by unfold p; simp
  rw [hs0] at hpt
  have hh : Real.exp (2*β*(t-s))*d t≤C := le_trans hpt hstart
  have hh' : d t≤C/Real.exp (2*β*(t-s)) := (le_div_iff₀ (Real.exp_pos _)).mpr (by nlinarith)
  rw [div_eq_mul_inv,←Real.exp_neg] at hh'
  convert hh' using 1
  ring

theorem bounded_ancient_contraction_unique (y z : ℝ→ℝ) (T β C : ℝ)
    (hβ : 0<β) (hC : 0≤C)
    (hbound : ∀ u≤T,(y u-z u)^2≤C)
    (hc : ContinuousOn (fun u=>(y u-z u)^2) (Iic T))
    (hder : ∀ u≤T,∃ v,HasDerivAt (fun w=>(y w-z w)^2) v u ∧ v≤ -2*β*(y u-z u)^2) :
    ∀ t≤T,y t=z t := by
  intro t ht
  have hlim : Tendsto (fun s : ℝ=>C*Real.exp (-2*β*(t-s))) atBot (𝓝 0) := by
    have hh : Tendsto (fun s:ℝ=> -2*β*(t-s)) atBot atBot := by
      apply Filter.tendsto_atBot.mpr
      intro r
      filter_upwards [eventually_le_atBot ((r+2*β*t)/(2*β))] with s hs
      have hh := (le_div_iff₀ (show 0<2*β by positivity)).mp hs
      nlinarith
    have hl := (Real.tendsto_exp_atBot.comp hh).const_mul C
    simpa only [mul_zero,Function.comp_apply] using hl
  have hh : (y t-z t)^2≤0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_le_atBot t] with s hs
    exact ancient_contraction_bound y z s t β C hs hβ hC (hbound s (le_trans hs ht))
      (hc.mono (fun _ hz=>le_trans hz.2 ht)) (fun u hu=>hder u (le_trans hu.2 ht))
  have he : y t-z t=0 := sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.ancient_contraction_bound
#print axioms ViramelisIV.bounded_ancient_contraction_unique
