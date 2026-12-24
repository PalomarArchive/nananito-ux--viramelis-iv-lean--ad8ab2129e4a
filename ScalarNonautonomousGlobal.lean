module
public import GlobalODE

@[expose] public section


open Set Filter
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem scalar_nonautonomous_global_from_vector (F : ℝ→ℝ→ℝ) (K L : ℝ≥0)
    (hLip : LipschitzWith K (fun z:ℝ×ℝ=>((1:ℝ),F z.1 z.2)))
    (hBound : ∀ z:ℝ×ℝ,‖((1:ℝ),F z.1 z.2)‖≤(L:ℝ)) :
    ∀ s q,∃ y : ℝ→ℝ,y s=q ∧ ∀ t,HasDerivAt y (F t (y t)) t := by
  intro s q
  obtain ⟨z,hz,hzd⟩ := bounded_lipschitz_ode_global (fun z:ℝ×ℝ=>((1:ℝ),F z.1 z.2)) (s,q) K L hLip hBound
  let t1:=fun u=>(z u).1
  let t2:=fun u=>(z u).2
  have ht1 : ∀ u,HasDerivAt t1 1 u := fun u=>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hzd u)
  have ht2 : ∀ u,HasDerivAt t2 (F (t1 u) (t2 u)) u := fun u=>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hzd u)
  have ht10 : t1 0=s := congrArg Prod.fst hz
  have ht20 : t2 0=q := congrArg Prod.snd hz
  let g:=fun u=>t1 u-u
  have hgd : ∀ u,HasDerivAt g 0 u := by
    intro u
    convert (ht1 u).sub (hasDerivAt_id u) using 1
    · rfl
    · norm_num
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t=>(hgd t).continuousAt
  have hg (u : ℝ) : g u=s := by
    have hg0 : g 0=s := by unfold g; rw [ht10,sub_zero]
    rcases lt_trichotomy u 0 with h|h|h
    · have hh:=derivative_zero_endpoint_eq g u 0 h hgc.continuousOn (fun z _=>hgd z)
      linarith
    · rwa [h]
    · have hh:=derivative_zero_endpoint_eq g 0 u h hgc.continuousOn (fun z _=>hgd z)
      linarith
  let y:=fun t=>t2 (t-s)
  have hy : y s=q := by unfold y; rw [sub_self,ht20]
  refine ⟨y,hy,?_⟩
  intro t
  have hh:= (ht2 (t-s)).comp t ((hasDerivAt_id t).sub_const s)
  have ht1' : t1 (t-s)=t := by have h:=hg (t-s); unfold g at h; linarith
  convert hh using 1
  · rfl
  · rw [mul_one,ht1']

end
end ViramelisIV
#print axioms ViramelisIV.scalar_nonautonomous_global_from_vector
