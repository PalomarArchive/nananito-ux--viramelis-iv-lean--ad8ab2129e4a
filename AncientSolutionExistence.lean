module
public import AncientApproximants

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem ancient_limit_is_solution (F : ℝ→ℝ→ℝ) (Y : ℕ→ℝ→ℝ) (y : ℝ→ℝ) (T : ℝ) (K : ℝ≥0)
    (hLip : ∀ t,LipschitzWith K (F t))
    (hY : ∀ j t,HasDerivAt (Y j) (F t (Y j t)) t)
    (hlim : ∀ t≤T,Tendsto (fun j=>Y j t) atTop (𝓝 (y t)))
    (hglobal : ∀ s q,∃ z : ℝ→ℝ,z s=q ∧ ∀ t,HasDerivAt z (F t (z t)) t) :
    ∀ t<T,HasDerivAt y (F t (y t)) t := by
  intro t ht
  let S:=t-1
  have hS : S<t := by unfold S; linarith
  obtain ⟨z,hz,hzd⟩ := hglobal S (y S)
  have hcZ : Continuous z := continuous_iff_continuousAt.mpr fun u=>(hzd u).continuousAt
  have hagree : ∀ u∈Icc S T,y u=z u := by
    intro u hu
    have hdist : ∀ j,dist (Y j u) (z u)≤dist (Y j S) (z S)*Real.exp ((K:ℝ)*(u-S)) := by
      intro j
      exact dist_le_of_trajectories_ODE (a:=S) (b:=T) (v:=F) (K:=K) (f:=Y j) (g:=z)
        (δ:=dist (Y j S) (z S)) hLip
        (fun v hv=>(hY j v).continuousAt.continuousWithinAt)
        (fun v hv=>(hY j v).hasDerivWithinAt)
        hcZ.continuousOn (fun v hv=>(hzd v).hasDerivWithinAt) le_rfl u hu
    have hlim1 : Tendsto (fun j=>dist (Y j u) (z u)) atTop (𝓝 (dist (y u) (z u))) :=
      (hlim u hu.2).dist tendsto_const_nhds
    have hlim2 : Tendsto (fun j=>dist (Y j S) (z S)*Real.exp ((K:ℝ)*(u-S))) atTop (𝓝 0) := by
      have hh := ((hlim S (le_trans hS.le ht.le)).dist (tendsto_const_nhds (x:=z S))).mul_const (Real.exp ((K:ℝ)*(u-S)))
      simpa only [hz,dist_self,zero_mul] using hh
    exact dist_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hdist)) dist_nonneg)
  have he : y=ᶠ[𝓝 t] z := by
    filter_upwards [Ioo_mem_nhds hS ht] with u hu
    exact hagree u (Ioo_subset_Icc_self hu)
  have hh := (hzd t).congr_of_eventuallyEq he
  rw [hagree t ⟨hS.le,ht.le⟩]
  exact hh

theorem ancient_bounded_solution_exists (F : ℝ→ℝ→ℝ) (T a b β y0 : ℝ) (K : ℝ≥0)
    (hab : a<b) (hβ : 0<β) (hy0 : y0∈Ioo a b)
    (hwall : ∀ t≤T,0<F t a ∧ F t b<0)
    (hcontract : ∀ u≤T,∀ p∈Icc a b,∀ q∈Icc a b,(p-q)*(F u p-F u q)≤ -β*(p-q)^2)
    (hLip : ∀ t,LipschitzWith K (F t))
    (hglobal : ∀ s q,∃ z : ℝ→ℝ,z s=q ∧ ∀ t,HasDerivAt z (F t (z t)) t) :
    ∃ y : ℝ→ℝ,(∀ t≤T,y t∈Icc a b) ∧ ∀ t<T,HasDerivAt y (F t (y t)) t := by
  have hex : ∀ j : ℕ,∃ y : ℝ→ℝ,y (T-(j:ℝ))=y0 ∧ ∀ t,HasDerivAt y (F t (y t)) t := fun j=>hglobal (T-(j:ℝ)) y0
  choose Y hY using hex
  obtain ⟨y,hy⟩ := ancient_approximants_have_limit F Y T a b β y0 hab hβ hy0 hwall hcontract hY
  exact ⟨y,fun t ht=>(hy t ht).1,ancient_limit_is_solution F Y y T K hLip (fun j t=>(hY j).2 t) (fun t ht=>(hy t ht).2) hglobal⟩

end
end ViramelisIV
#print axioms ViramelisIV.ancient_limit_is_solution
#print axioms ViramelisIV.ancient_bounded_solution_exists
