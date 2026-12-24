module
public import ACXSmooth

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_comp_smooth_open (f g v : ℝ→ℝ) (s T a b : ℝ)
    (hT : s≤T) (hf : AbsolutelyContinuousOnInterval f s T)
    (hRange : ∀ t∈Icc s T,a<f t ∧ f t<b)
    (hd : ∀ z∈Ioo a b,HasDerivAt g (v z) z)
    (hv : ContinuousOn v (Ioo a b)) :
    AbsolutelyContinuousOnInterval (g ∘ f) s T := by
  have hc : ContinuousOn f (Icc s T) := by simpa only [uIcc_of_le hT] using hf.continuousOn
  obtain ⟨l,hl,hlmin⟩:=isCompact_Icc.exists_isMinOn (show (Icc s T).Nonempty from ⟨s,le_rfl,hT⟩) hc
  obtain ⟨r,hr,hrmax⟩:=isCompact_Icc.exists_isMaxOn (show (Icc s T).Nonempty from ⟨s,le_rfl,hT⟩) hc
  let L:=f l
  let R:=f r
  have hsub : Icc L R ⊆ Ioo a b := by
    intro z hz
    exact ⟨lt_of_lt_of_le (hRange l hl).1 hz.1,lt_of_le_of_lt hz.2 (hRange r hr).2⟩
  have hcV : ContinuousOn (fun z=>|v z|) (Icc L R) := (hv.mono hsub).abs
  obtain ⟨K,hK⟩:=(isCompact_Icc.image_of_continuousOn hcV).bddAbove
  let C : NNReal:=⟨max K 0,le_max_right _ _⟩
  have hC (z : ℝ) (hz : z∈Icc L R) : |v z|≤C :=
    le_trans (hK ⟨z,hz,rfl⟩) (le_max_left _ _)
  have hg : ContinuousOn g (Icc L R) := fun z hz=>(hd z (hsub hz)).continuousAt.continuousWithinAt
  have hLip : LipschitzOnWith C g (Icc L R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rcases lt_trichotomy x y with h|h|h
    · have hxy : Icc x y⊆Icc L R := Icc_subset_Icc hx.1 hy.2
      have hh := derivative_abs_endpoint g v x y C h (hg.mono hxy)
        (fun z hz=>hd z (hsub (hxy ⟨hz.1.le,hz.2.le⟩))) (fun z hz=>hC z (hxy ⟨hz.1.le,hz.2.le⟩))
      rw [dist_comm (g x),dist_comm x,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h.le)]
      exact hh
    · rw [h,dist_self,dist_self,mul_zero]
    · have hyx : Icc y x⊆Icc L R := Icc_subset_Icc hy.1 hx.2
      have hh := derivative_abs_endpoint g v y x C h (hg.mono hyx)
        (fun z hz=>hd z (hsub (hyx ⟨hz.1.le,hz.2.le⟩))) (fun z hz=>hC z (hyx ⟨hz.1.le,hz.2.le⟩))
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h.le)]
      exact hh
  apply hLip.comp_absolutelyContinuousOnInterval _ hf
  intro t ht
  rw [uIcc_of_le hT] at ht
  exact ⟨hlmin ht,hrmax ht⟩

theorem ac_entropy_composition (x : ℝ→ℝ) (s T p : ℝ)
    (hT : s≤T) (hx : AbsolutelyContinuousOnInterval x s T)
    (hstate : ∀ t∈Icc s T,0<x t ∧ x t<1) :
    AbsolutelyContinuousOnInterval (fun t=>binaryEntropyGap p (x t)) s T := by
  apply ac_comp_smooth_open x (binaryEntropyGap p) (fun z=>(z-p)/X z) s T 0 1 hT hx hstate
  · intro z hz; exact entropy_deriv p z hz
  · intro z hz
    have hzX : X z≠0 := (mul_pos hz.1 (sub_pos.mpr hz.2)).ne'
    have h : ContinuousAt (fun z:ℝ=>X z) z := by unfold X; fun_prop
    exact ((show ContinuousAt (fun z:ℝ=>z-p) z by fun_prop).div h hzX).continuousWithinAt

theorem ac_lower_potential_composition (m : ℝ→ℝ) (s T b r η : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hT : s≤T)
    (hm : AbsolutelyContinuousOnInterval m s T)
    (hstate : ∀ t∈Icc s T,0<m t ∧ m t<b) :
    AbsolutelyContinuousOnInterval (fun t=>stripPotential b r η (m t)) s T := by
  let v:=fun z=> -(activeF b 0 0 z-activeF b 0 0 r)/(η*M z*(z-b))
  apply ac_comp_smooth_open m (stripPotential b r η) v s T 0 b hT hm hstate
  · intro z hz
    exact strip_potential_deriv b 0 0 η z r hb hη.ne' ⟨hz.1,lt_trans hz.2 hb.2⟩ hz.2.ne
  · intro z hz
    have hnum : ContinuousAt (fun z=> -(activeF b 0 0 z-activeF b 0 0 r)) z := by unfold activeF; fun_prop
    have hden : ContinuousAt (fun z=>η*M z*(z-b)) z := by unfold M; fun_prop
    have hne : η*M z*(z-b)≠0 := mul_ne_zero (mul_ne_zero hη.ne' (mul_pos hz.1 (sub_pos.mpr (lt_trans hz.2 hb.2))).ne') (sub_ne_zero.mpr hz.2.ne)
    exact (hnum.div hden hne).continuousWithinAt

theorem ac_lower_energy (x m : ℝ→ℝ) (s T b r p η : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hT : s≤T)
    (hx : AbsolutelyContinuousOnInterval x s T) (hm : AbsolutelyContinuousOnInterval m s T)
    (hstate : ∀ t∈Icc s T,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<b)) :
    AbsolutelyContinuousOnInterval (fun t=>activeEnergy b r p η (x t) (m t)) s T := by
  have h1 := ac_entropy_composition x s T p hT hx (fun t ht=>(hstate t ht).1)
  have h2 := ac_lower_potential_composition m s T b r η hb hη hT hm (fun t ht=>(hstate t ht).2)
  have h3 : AbsolutelyContinuousOnInterval (fun _ : ℝ=>stripPotential b r η r) s T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact contDiff_const.contDiffOn
  exact (h1.fun_add h2).fun_sub h3

end
end ViramelisIV
#print axioms ViramelisIV.ac_comp_smooth_open
#print axioms ViramelisIV.ac_entropy_composition
#print axioms ViramelisIV.ac_lower_potential_composition
#print axioms ViramelisIV.ac_lower_energy
