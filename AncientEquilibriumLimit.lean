module
public import AncientPerturbation

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ancient_equilibrium_limit (F : ℝ→ℝ→ℝ) (y : ℝ→ℝ) (T a b β y0 : ℝ)
    (hab : a<b) (hβ : 0<β) (hy0 : y0∈Icc a b)
    (hstate : ∀ t<T,y t∈Icc a b)
    (hdy : ∀ t<T,HasDerivAt y (F t (y t)) t)
    (hcontract : ∀ t<T,∀ p∈Icc a b,∀ q∈Icc a b,(p-q)*(F t p-F t q)≤ -β*(p-q)^2)
    (hlim : Tendsto (fun t=>F t y0) atBot (𝓝 0)) :
    Tendsto y atBot (𝓝 y0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e:=β*ε/2
  have he : 0<e := by unfold e; positivity
  have hev : ∀ᶠ t in atBot,|F t y0|<e := by
    have hh := Metric.tendsto_nhds.mp hlim e he
    simpa only [Real.dist_eq,sub_zero] using hh
  obtain ⟨S,hS⟩ := eventually_atBot.mp hev
  let T':=min S T-1
  have hT'S : T'<S := by unfold T'; linarith [min_le_left S T]
  have hT'T : T'<T := by unfold T'; linarith [min_le_right S T]
  let z:=fun _ : ℝ=>y0
  let G:=fun t p=>F t p-F t y0
  have hdz : ∀ t<T',HasDerivAt z (G t (z t)) t := by
    intro t _
    unfold G z
    rw [sub_self]
    exact hasDerivAt_const t y0
  have hclose : ∀ t<T',∀ p∈Icc a b,|F t p-G t p|≤e := by
    intro t ht p hp
    have hh := (hS t (le_of_lt (lt_trans ht hT'S))).le
    unfold G
    rwa [sub_sub_cancel]
  have hh := ancient_perturbation_bound y z F G T' a b β e hab hβ he.le
    (fun t ht=>⟨hstate t (lt_trans ht hT'T),hy0⟩) (fun t ht=>hdy t (lt_trans ht hT'T)) hdz
    (fun t ht=>hcontract t (lt_trans ht hT'T)) hclose
  filter_upwards [eventually_lt_atBot T'] with t ht
  rw [Real.dist_eq]
  have hh' := hh t ht
  unfold z e at hh'
  have heq : β*ε/2/β=ε/2 := by field_simp [hβ.ne']
  rw [heq] at hh'
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.ancient_equilibrium_limit
