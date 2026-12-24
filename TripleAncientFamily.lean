module
public import TripleUniformRemainder
public import AncientFamilyDifferentiable
public import RegularBoxGlobal

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem triple_partial_uniform_bounds (F : ℝ×ℝ×ℝ→ℝ) (ρ ε a b : ℝ)
    (hCD : ∀ z∈regularParameterBox ρ ε a b,ContDiffAt ℝ 1 F z) :
    ∃ B≥0,∀ z∈regularParameterBox ρ ε a b,
      |partialP F z.1 z.2.1 z.2.2|≤B ∧ |partialY F z.1 z.2.1 z.2.2|≤B := by
  let Q:=regularParameterBox ρ ε a b
  let P:=fun z:ℝ×ℝ×ℝ=>partialP F z.1 z.2.1 z.2.2
  let D:=fun z:ℝ×ℝ×ℝ=>partialY F z.1 z.2.1 z.2.2
  have hcP : ContinuousOn P Q := fun z hz=>(triple_parameter_partial_continuousAt F z.1 z.2.1 z.2.2 (hCD z hz)).continuousWithinAt
  have hcD : ContinuousOn D Q := fun z hz=>(triple_height_partial_continuousAt F z.1 z.2.1 z.2.2 (hCD z hz)).continuousWithinAt
  obtain ⟨BP,hP⟩ := ((regular_parameter_box_compact ρ ε a b).image_of_continuousOn hcP.abs).bddAbove
  obtain ⟨BD,hD⟩ := ((regular_parameter_box_compact ρ ε a b).image_of_continuousOn hcD.abs).bddAbove
  let B:=max (max BP BD) 0
  exact ⟨B,le_max_right _ _,fun z hz=>⟨le_trans (hP ⟨z,hz,rfl⟩) (le_trans (le_max_left _ _) (le_max_left _ _)),
    le_trans (hD ⟨z,hz,rfl⟩) (le_trans (le_max_right _ _) (le_max_left _ _))⟩⟩

theorem triple_ancient_family (F : ℝ×ℝ×ℝ→ℝ) (ρ ε a b β y0 : ℝ)
    (_hρ : 0<ρ) (hε : 0<ε) (hab : a<b) (hβ : 0<β) (hy0 : y0∈Ioo a b)
    (hCD : ∀ z∈regularParameterBox ρ ε a b,ContDiffAt ℝ 1 F z)
    (hD : ∀ z∈regularParameterBox ρ ε a b,partialY F z.1 z.2.1 z.2.2≤ -β)
    (hwall : ∀ p∈Icc (-ρ) ρ,∀ u∈Icc 0 ε,0<F (p,u,a) ∧ F (p,u,b)<0) :
    ∃ Y : ℝ→ℝ→ℝ,∃ L≥0,
      (∀ p∈Icc (-ρ) ρ,(∀ t≤0,Y p t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t) ∧
      (∀ p∈Icc (-ρ) ρ,∀ q∈Icc (-ρ) ρ,∀ t<0,|Y p t-Y q t|≤L*|p-q|) := by
  let P:=Icc (-ρ) ρ
  let G:=fun p t y=>F (p,ε*Real.exp (min t 0),clampReal a b y)
  have hu (t : ℝ) : ε*Real.exp (min t 0)∈Icc 0 ε := by
    have hh := Real.exp_le_exp.mpr (min_le_right t 0)
    rw [Real.exp_zero] at hh
    exact ⟨mul_nonneg hε.le (Real.exp_pos _).le,by nlinarith [mul_le_mul_of_nonneg_left hh hε.le]⟩
  have hwall' : ∀ p∈P,∀ t≤0,0<G p t a ∧ G p t b<0 := by
    intro p hp t _
    unfold G
    rw [clampReal_eq a b a ⟨le_rfl,hab.le⟩,clampReal_eq a b b ⟨hab.le,le_rfl⟩]
    exact hwall p hp _ (hu t)
  have hcon := triple_box_contraction F ρ ε a b β hCD hD
  have hcon' : ∀ p∈P,∀ t≤0,∀ y∈Icc a b,∀ z∈Icc a b,(y-z)*(G p t y-G p t z)≤ -β*(y-z)^2 := by
    intro p hp t _ y hy z hz
    unfold G
    rw [clampReal_eq a b y hy,clampReal_eq a b z hz]
    exact hcon p hp _ (hu t) y hy z hz
  obtain ⟨L,hL,hLB⟩ := triple_parameter_bound F ρ ε a b hCD
  have hclose : ∀ p∈P,∀ q∈P,∀ t<0,∀ y∈Icc a b,|G p t y-G q t y|≤L*|p-q| := by
    intro p hp q hq t _ y hy
    unfold G
    rw [clampReal_eq a b y hy]
    exact hLB q hq p hp _ (hu t) y hy
  have hGlobal : ∀ p∈P,∃ K : ℝ≥0,(∀ t,LipschitzWith K (G p t)) ∧ ∀ s q,∃ z : ℝ→ℝ,z s=q ∧ ∀ t,HasDerivAt z (G p t (z t)) t := by
    intro p hp
    apply regular_box_global_scalar (fun u y=>F (p,u,y)) ε a b hab.le hε
    intro z hz
    have hu' : ε*z.1∈Icc 0 ε := ⟨mul_nonneg hε.le hz.1.1,by nlinarith [mul_le_mul_of_nonneg_left hz.1.2 hε.le]⟩
    have hCD' := hCD (p,ε*z.1,z.2) ⟨hp,hu',hz.2⟩
    have hJ : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>(p,ε*z.1,z.2)) z := by fun_prop
    have hG' := hCD'.comp z hJ
    have hG : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>F (p,ε*z.1,z.2)) z := hG'
    exact ((contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ×ℝ=>(1:ℝ)) z).prodMk hG).contDiffWithinAt
  obtain ⟨Y,hY,hYL⟩ := ancient_parameter_family_exists G P 0 a b β y0 L hab hβ hy0 hL hwall' hcon' hclose
    (fun p hp=>by obtain ⟨K,hK,_⟩ := hGlobal p hp; exact ⟨K,hK⟩) (fun p hp=>by obtain ⟨_,_,hh⟩ := hGlobal p hp; exact hh)
  refine ⟨Y,L/β,div_nonneg hL hβ.le,?_,hYL⟩
  intro p hp
  refine ⟨(hY p hp).1,?_⟩
  intro t ht
  have hh:=(hY p hp).2 t ht
  unfold G at hh
  rw [min_eq_left ht.le,clampReal_eq a b (Y p t) ((hY p hp).1 t ht.le)] at hh
  exact hh

end
end ViramelisIV
#print axioms ViramelisIV.triple_partial_uniform_bounds
#print axioms ViramelisIV.triple_ancient_family
