module
public import AncientPerturbation
public import AncientSolutionExistence

@[expose] public section


open Set Filter
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem joint_ancient_parameter_family_exists {E : Type*} [PseudoMetricSpace E] (F : E→ℝ→ℝ→ℝ) (P : Set E)
    (T a b β y0 L : ℝ)
    (hab : a<b) (hβ : 0<β) (hy0 : y0∈Ioo a b) (hL : 0≤L)
    (hwall : ∀ p∈P,∀ t≤T,0<F p t a ∧ F p t b<0)
    (hcontract : ∀ p∈P,∀ t≤T,∀ u∈Icc a b,∀ v∈Icc a b,(u-v)*(F p t u-F p t v)≤ -β*(u-v)^2)
    (hclose : ∀ p∈P,∀ q∈P,∀ t<T,∀ u∈Icc a b,|F p t u-F q t u|≤L*dist p q)
    (hLip : ∀ p∈P,∃ K : ℝ≥0,∀ t,LipschitzWith K (F p t))
    (hglobal : ∀ p∈P,∀ s q,∃ z : ℝ→ℝ,z s=q ∧ ∀ t,HasDerivAt z (F p t (z t)) t) :
    ∃ Y : E→ℝ→ℝ,
      (∀ p∈P,(∀ t≤T,Y p t∈Icc a b) ∧ ∀ t<T,HasDerivAt (Y p) (F p t (Y p t)) t) ∧
      ∀ p∈P,∀ q∈P,∀ t<T,|Y p t-Y q t|≤(L/β)*dist p q := by
  have hex : ∀ p∈P,∃ y : ℝ→ℝ,(∀ t≤T,y t∈Icc a b) ∧ ∀ t<T,HasDerivAt y (F p t (y t)) t := by
    intro p hp
    obtain ⟨K,hK⟩ := hLip p hp
    exact ancient_bounded_solution_exists (F p) T a b β y0 K hab hβ hy0 (hwall p hp) (hcontract p hp) hK (hglobal p hp)
  choose Yp hYp using hex
  classical
  let Y:=fun p=>if h:p∈P then Yp p h else (fun _=>y0)
  have hY : ∀ p∈P,(∀ t≤T,Y p t∈Icc a b) ∧ ∀ t<T,HasDerivAt (Y p) (F p t (Y p t)) t := by
    intro p hp
    simpa only [Y,dite_eq_left hp] using hYp p hp
  refine ⟨Y,hY,?_⟩
  intro p hp q hq t ht
  have hh := ancient_perturbation_bound (Y p) (Y q) (F p) (F q) T a b β (L*dist p q) hab hβ
    (mul_nonneg hL (dist_nonneg))
    (fun s hs=>⟨(hY p hp).1 s hs.le,(hY q hq).1 s hs.le⟩)
    (hY p hp).2 (hY q hq).2 (fun s hs=>hcontract p hp s hs.le) (hclose p hp q hq) t ht
  convert hh using 1
  ring

end
end ViramelisIV
#print axioms ViramelisIV.joint_ancient_parameter_family_exists