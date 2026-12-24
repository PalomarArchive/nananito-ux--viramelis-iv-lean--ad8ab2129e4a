module
public import Mathlib.Analysis.ODE.Gronwall
public import FiniteVariationInteriorGronwall
public import JointFiniteDirectional

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 700000

theorem finite_linear_variation_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ→E→L[ℝ] E) (D : ℝ→E) (v w : ℝ→E) (T : ℝ) (K : NNReal)
    (hT : 0<T) (hK : ∀ t,‖A t‖≤(K:ℝ))
    (hvC : ContinuousOn v (Icc 0 T)) (hwC : ContinuousOn w (Icc 0 T))
    (hv0 : v 0=w 0)
    (hv : ∀ t∈Ioo 0 T,HasDerivAt v (A t (v t)+D t) t)
    (hw : ∀ t∈Ioo 0 T,HasDerivAt w (A t (w t)+D t) t) :
    ∀ t∈Icc 0 T,v t=w t := by
  let F:=fun t v=>A t v+D t
  have hLip : ∀ t,LipschitzWith K (F t) := by
    intro t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    unfold F
    rw [add_sub_add_right_eq_sub,←map_sub]
    exact ((A t).le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _))
  have hb:=finite_variation_interior_gronwall F K v w (fun t=>F t (v t)) (fun t=>F t (w t)) T 0 0
    hT hLip hvC hwC hv hw (by simp) (by simp)
  intro t ht
  have hh:=hb t ht
  rw [hv0,dist_self,zero_add] at hh
  have hz : gronwallBound 0 (K:ℝ) 0 t=0 := by unfold gronwallBound; split_ifs <;> simp
  rw [hz] at hh
  exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)

theorem finite_linear_family_clm (A : ℝ→(ℝ×ℝ)→L[ℝ] (ℝ×ℝ))
    (D : ℝ→ShootingFullParams→L[ℝ] (ℝ×ℝ)) (L0 : ShootingFullParams→L[ℝ] (ℝ×ℝ))
    (V : ShootingFullParams→ℝ→(ℝ×ℝ)) (T : ℝ) (K : NNReal)
    (hT : 0<T) (hK : ∀ t,‖A t‖≤(K:ℝ))
    (hV0 : ∀ h,V h 0=L0 h) (hVc : ∀ h,ContinuousOn (V h) (Icc 0 T))
    (hVd : ∀ h,∀ t∈Ioo 0 T,HasDerivAt (V h) (A t (V h t)+D t h) t) :
    ∀ t∈Icc 0 T,∃ L : ShootingFullParams→L[ℝ] (ℝ×ℝ),∀ h,L h=V h t := by
  intro t ht
  have hadd (h j : ShootingFullParams) : V (h+j) t=V h t+V j t := by
    apply finite_linear_variation_unique A (fun s=>D s (h+j)) (V (h+j)) (fun s=>V h s+V j s) T K hT hK
      (hVc (h+j)) ((hVc h).add (hVc j)) (by simp [hV0]) (hVd (h+j)) _ t ht
    intro s hs
    convert (hVd h s hs).add (hVd j s hs) using 1
    rw [map_add,map_add]
    abel
  have hsmul (c : ℝ) (h : ShootingFullParams) : V (c • h) t=c • V h t := by
    apply finite_linear_variation_unique A (fun s=>D s (c • h)) (V (c • h)) (fun s=>c • V h s) T K hT hK
      (hVc (c • h)) ((hVc h).const_smul c) (by simp [hV0]) (hVd (c • h)) _ t ht
    intro s hs
    convert (hVd h s hs).const_smul c using 1
    rw [map_smul,map_smul,smul_add]
  let L : ShootingFullParams→ₗ[ℝ] (ℝ×ℝ) :=
    { toFun := fun h=>V h t
      map_add' := hadd
      map_smul' := hsmul }
  exact ⟨L.toContinuousLinearMap,fun _=>rfl⟩

end
end ViramelisIV
#print axioms ViramelisIV.finite_linear_variation_unique
#print axioms ViramelisIV.finite_linear_family_clm
