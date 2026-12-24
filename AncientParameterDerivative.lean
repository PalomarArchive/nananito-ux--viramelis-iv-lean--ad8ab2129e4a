module
public import AncientPerturbation

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ancient_parameter_derivative_from_uniform_remainder
    (F : ℝ→ℝ→ℝ→ℝ) (Y : ℝ→ℝ→ℝ) (A B v : ℝ→ℝ) (p T β L M r : ℝ)
    (hβ : 0<β) (hr : 0<r) (hL : 0≤L) (_hM : 0≤M)
    (hA : ∀ t<T,A t≤ -β)
    (hY : ∀ h,|h|<r → ∀ t<T,HasDerivAt (Y (p+h)) (F (p+h) t (Y (p+h) t)) t)
    (hY0 : ∀ t<T,HasDerivAt (Y p) (F p t (Y p t)) t)
    (hbound : ∀ h,0 < |h| → |h|<r → ∀ t<T,|(Y (p+h) t-Y p t)/h|≤L)
    (hv : ∀ t<T,HasDerivAt v (A t*v t+B t) t)
    (hvB : ∀ t<T,|v t|≤M)
    (hrem : ∀ ε>0,∃ δ>0,∀ h,0 < |h| → |h|<δ → |h|<r → ∀ t<T,
      |(F (p+h) t (Y (p+h) t)-F p t (Y p t))/h -
        (A t*((Y (p+h) t-Y p t)/h)+B t)|≤ε) :
    ∀ t<T,HasDerivAt (fun q=>Y q t) (v t) p := by
  intro t ht
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e:=β*ε/2
  have he : 0<e := by unfold e; positivity
  obtain ⟨δ,hδ,hrem'⟩ := hrem e he
  let ρ:=min δ r
  have hρ : 0<ρ := lt_min hδ hr
  have hnear : ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ),0 < |h| ∧ |h|<ρ := by
    have h1 : ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ),h≠0 := self_mem_nhdsWithin
    have h2 : ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ),|h|<ρ := nhdsWithin_le_nhds (continuous_abs.continuousAt (Iio_mem_nhds (show |(0:ℝ)|<ρ by simpa only [abs_zero] using hρ)))
    exact h1.and h2 |>.mono (fun h hh=>⟨abs_pos.mpr hh.1,hh.2⟩)
  filter_upwards [hnear] with h hh
  have hh0 : h≠0 := abs_pos.mp hh.1
  have hhR : |h|<r := lt_of_lt_of_le hh.2 (min_le_right _ _)
  have hhD : |h|<δ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  let q:=fun s=>(Y (p+h) s-Y p s)/h
  let Eq:=fun s=>(F (p+h) s (Y (p+h) s)-F p s (Y p s))/h
  let W:=fun s=>Eq s-(A s*q s+B s)
  let F' := fun s y=>A s*y+B s+W s
  let G' := fun s y=>A s*y+B s
  have hq : ∀ s<T,HasDerivAt q (F' s (q s)) s := by
    intro s hs
    have hq' := ((hY h hhR s hs).sub (hY0 s hs)).div_const h
    convert hq' using 1
    unfold F' W Eq
    ring
  let C:=max L M
  have hC : 0≤C := le_trans hL (le_max_left _ _)
  -- A slightly wider interval is nonempty even if both bounds vanish.
  let R:=C+1
  have hR : 0<R := by unfold R; linarith
  have hstate : ∀ s<T,q s∈Icc (-R) R ∧ v s∈Icc (-R) R := by
    intro s hs
    have h1 := abs_le.mp (hbound h hh.1 hhR s hs)
    have h2 := abs_le.mp (hvB s hs)
    have hLR : L≤R := by unfold R C; linarith [le_max_left L M]
    have hMR : M≤R := by unfold R C; linarith [le_max_right L M]
    exact ⟨⟨by linarith [h1.1],by linarith [h1.2]⟩,⟨by linarith [h2.1],by linarith [h2.2]⟩⟩
  have hc : ∀ s<T,∀ u∈Icc (-R) R,∀ w∈Icc (-R) R,(u-w)*(F' s u-F' s w)≤ -β*(u-w)^2 := by
    intro s hs u _ w _
    unfold F'
    nlinarith [mul_le_mul_of_nonneg_right (hA s hs) (sq_nonneg (u-w))]
  have hclose : ∀ s<T,∀ u∈Icc (-R) R,|F' s u-G' s u|≤e := by
    intro s hs u _
    unfold F' G'
    have hh' : A s*u+B s+W s-(A s*u+B s)=W s := by ring
    rw [hh']
    exact hrem' h hh.1 hhD hhR s hs
  have hqv := ancient_perturbation_bound q v F' G' T (-R) R β e (by linarith) hβ he.le hstate hq hv hc hclose t ht
  rw [Real.dist_eq,smul_eq_mul]
  have hdiv : e/β=ε/2 := by unfold e; field_simp [hβ.ne']
  rw [hdiv] at hqv
  have hqv' : |h⁻¹*(Y (p+h) t-Y p t)-v t|≤ε/2 := by simpa only [q,div_eq_mul_inv,mul_comm] using hqv
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.ancient_parameter_derivative_from_uniform_remainder
