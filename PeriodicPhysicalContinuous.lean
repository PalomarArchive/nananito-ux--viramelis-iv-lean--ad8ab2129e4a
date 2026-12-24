module
public import PeriodicPhysicalPhase
public import Mathlib.Topology.Order.LeftRight

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem periodic_extension_continuous (f : ℝ→ℝ) (P : ℝ)
    (hP : 0<P) (hf : Continuous f) (hend : f P=f 0) :
    Continuous (fun t=>f (periodPhase P t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_iff_continuous_left'_right'.mpr
  let z:=⌊t/P⌋
  let g:=fun u:ℝ=>u-P*(z:ℝ)
  have hg : Continuous g := by unfold g; fun_prop
  have hgt : g t=periodPhase P t := rfl
  have hmem:=period_phase_mem P t hP
  constructor
  · rcases eq_or_lt_of_le hmem.1 with hzero|hpos
    · let g':=fun u:ℝ=>u-P*((z-1:ℤ):ℝ)
      have hk : t=P*(z:ℝ) := by
        change 0=t-P*(z:ℝ) at hzero
        linarith
      have hlow : P*((z:ℝ)-1)<t := by rw [hk]; linarith
      have hloc : ∀ᶠ u in 𝓝[<] t,periodPhase P u=g' u := by
        filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hlow)] with u hut hu
        change P*((z:ℝ)-1)<u at hu
        change u<t at hut
        have hfloor : ⌊u/P⌋=z-1 := Int.floor_eq_iff.mpr ⟨
          (le_div_iff₀ hP).mpr (by push_cast; linarith),(div_lt_iff₀ hP).mpr (by push_cast; linarith [show u<t from hut])⟩
        unfold periodPhase g'
        rw [hfloor]
      have hgp : g' t=P := by unfold g'; push_cast; rw [hk]; ring
      have hh : Tendsto (f∘g') (𝓝[<] t) (𝓝 (f (periodPhase P t))) := by
        have hg' : Continuous g' := by unfold g'; fun_prop
        have h := (hf.comp hg').continuousAt.tendsto.mono_left (show 𝓝[<] t≤𝓝 t from nhdsWithin_le_nhds)
        rw [Function.comp_apply,hgp,hend] at h
        rw [←hzero]
        exact h
      exact hh.congr' (by filter_upwards [hloc] with u hu; simp only [Function.comp_apply,hu])
    · have hlow : P*(z:ℝ)<t := by change 0<t-P*(z:ℝ) at hpos; linarith
      have hhigh : t<P*((z:ℝ)+1) := by
        have hh := hmem.2
        change t-P*(z:ℝ)<P at hh
        linarith
      have hloc : ∀ᶠ u in 𝓝[<] t,periodPhase P u=g u := by
        filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hlow)] with u hut hu
        change P*(z:ℝ)<u at hu
        change u<t at hut
        have hfloor : ⌊u/P⌋=z := Int.floor_eq_iff.mpr ⟨
          (le_div_iff₀ hP).mpr (by linarith),(div_lt_iff₀ hP).mpr (by linarith [show u<t from hut])⟩
        unfold periodPhase g
        rw [hfloor]
      have hh : Tendsto (f∘g) (𝓝[<] t) (𝓝 (f (periodPhase P t))) := by
        have h := (hf.comp hg).continuousAt.tendsto.mono_left (show 𝓝[<] t≤𝓝 t from nhdsWithin_le_nhds)
        rw [Function.comp_apply,hgt] at h
        exact h
      exact hh.congr' (by filter_upwards [hloc] with u hu; simp only [Function.comp_apply,hu])
  · have hh : Tendsto (f∘g) (𝓝[>] t) (𝓝 (f (periodPhase P t))) := by
      have h := (hf.comp hg).continuousAt.tendsto.mono_left (show 𝓝[>] t≤𝓝 t from nhdsWithin_le_nhds)
      rw [Function.comp_apply,hgt] at h
      exact h
    exact hh.congr' (by filter_upwards [period_phase_right_local P t hP] with u hu; rw [Function.comp_apply,hu])

end
end ViramelisIV
#print axioms ViramelisIV.periodic_extension_continuous
