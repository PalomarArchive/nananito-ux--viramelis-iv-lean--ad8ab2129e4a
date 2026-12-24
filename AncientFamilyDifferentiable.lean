module
public import AncientParameterDerivative
public import AncientLinearVariation

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ancient_parameter_family_differentiable (F : ℝ→ℝ→ℝ→ℝ) (Y : ℝ→ℝ→ℝ)
    (A B : ℝ→ℝ) (p T β L M r K : ℝ)
    (hβ : 0<β) (hr : 0<r) (hL : 0≤L) (hM : 0≤M) (hK : 0≤K)
    (hAc : Continuous A) (hBc : Continuous B)
    (hA : ∀ t≤T,A t≤ -β) (hAb : ∀ t,|A t|≤K) (hBb : ∀ t≤T,|B t|≤M)
    (hY : ∀ h,|h|<r → ∀ t<T,HasDerivAt (Y (p+h)) (F (p+h) t (Y (p+h) t)) t)
    (hY0 : ∀ t<T,HasDerivAt (Y p) (F p t (Y p t)) t)
    (hLip : ∀ h,|h|<r → ∀ t<T,|Y (p+h) t-Y p t|≤L*|h|)
    (hrem : ∀ ε>0,∃ δ>0,∀ h,0 < |h| → |h|<δ → |h|<r → ∀ t<T,
      |(F (p+h) t (Y (p+h) t)-F p t (Y p t))/h -
        (A t*((Y (p+h) t-Y p t)/h)+B t)|≤ε) :
    ∃ v : ℝ→ℝ,(∀ t≤T,|v t|≤M/β+1) ∧ (∀ t<T,HasDerivAt v (A t*v t+B t) t) ∧
      ∀ t<T,HasDerivAt (fun q=>Y q t) (v t) p := by
  obtain ⟨v,hvB,hvd⟩ := bounded_ancient_linear_variation A B T β K M hβ hK hM hAc hBc hA hAb hBb
  have hbound : ∀ h,0 < |h| → |h|<r → ∀ t<T,|(Y (p+h) t-Y p t)/h|≤L := by
    intro h hh hr' t ht
    rw [abs_div]
    exact (div_le_iff₀ hh).mpr (hLip h hr' t ht)
  exact ⟨v,hvB,hvd,ancient_parameter_derivative_from_uniform_remainder F Y A B v p T β L (M/β+1) r hβ hr hL
    (by linarith [div_nonneg hM hβ.le]) (fun t ht=>hA t ht.le) hY hY0 hbound hvd (fun t ht=>hvB t ht.le) hrem⟩

end
end ViramelisIV
#print axioms ViramelisIV.ancient_parameter_family_differentiable
