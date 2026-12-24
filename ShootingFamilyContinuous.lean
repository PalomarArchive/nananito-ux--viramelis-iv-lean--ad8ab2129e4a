module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import ParamShooting
public import FiniteFamilyContinuous

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem finite_shooting_family_variation_continuous
    (Z : ℝ→ℝ→ℝ×ℝ) (a b H c k η κ χ A N T L : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hA : 0<A) (hAN : A≤N) (hNb : N<b)
    (hT : 0<T) (hL : 0≤L)
    (hZ : ∀ p, Z p 0=(shootingF b (k+κ*p) a,a) ∧
        ∀ t,HasDerivAt (Z p) (paramShooting b H c k η κ χ (p,clampRect A N (Z p t))) t)
    (hLip : ∀ p,∀ t∈Icc 0 T,dist (Z p t) (Z 0 t)≤L*|p|)
    (hbase : ∀ t∈Icc 0 T,Z 0 t∈Ioo 0 1 ×ˢ Ioo A N) :
    ∃ V : ℝ→ℝ×ℝ,V 0=(-κ*shootingH b a,0) ∧ ContinuousOn V (Icc 0 T) ∧
      (∀ t∈Icc 0 T,HasDerivAt (fun p=>Z p t) (V t) 0) ∧
      ∀ t∈Ioo 0 T,HasDerivAt V ((fderiv ℝ (paramShooting b H c k η κ χ) (0,Z 0 t)) (1,V t)) t := by
  let S:= Ioo (0:ℝ) 1 ×ˢ Ioo A N
  let C:= Icc (-1:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc A N)
  have hc : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcv : Convex ℝ C := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hCD : ∀ z∈C,ContDiffAt ℝ 1 (paramShooting b H c k η κ χ) z := by
    intro z hz
    exact param_shooting_contDiffAt b H c k η κ χ z hb hη
      ⟨lt_of_lt_of_le hA hz.2.2.1,lt_of_le_of_lt hz.2.2.2 hNb⟩
  have hcont : Continuous (Z 0) := continuous_iff_continuousAt.mpr (fun t=>((hZ 0).2 t).continuousAt)
  have hK : IsCompact (Z 0 '' Icc 0 T) := isCompact_Icc.image hcont
  obtain ⟨δ,hδ,hδsub⟩ := hK.exists_thickening_subset_open (isOpen_Ioo.prod isOpen_Ioo) (by
    rintro z ⟨t,ht,rfl⟩
    exact hbase t ht)
  let ρ:=min 1 (δ/(L+1))
  have hρ : 0<ρ := lt_min zero_lt_one (div_pos hδ (by linarith))
  have hY : ∀ p,|p|<ρ → ∀ t∈Icc 0 T,(p,Z p t)∈C ∧
    HasDerivAt (Z p) (paramShooting b H c k η κ χ (p,Z p t)) t := by
    intro p hp t ht
    have hdist : dist (Z p t) (Z 0 t)<δ := by
      have hh := (lt_div_iff₀ (show 0<L+1 by linarith)).mp (lt_of_lt_of_le hp (min_le_right _ _))
      nlinarith [hLip p t ht,abs_nonneg p]
    have hmem : Z p t∈S := hδsub (Metric.mem_thickening_iff.mpr ⟨Z 0 t,⟨t,ht,rfl⟩,hdist⟩)
    have hmem' : Z p t∈Icc (0:ℝ) 1 ×ˢ Icc A N := ⟨Ioo_subset_Icc_self hmem.1,Ioo_subset_Icc_self hmem.2⟩
    have hp1 := abs_lt.mp (lt_of_lt_of_le hp (min_le_left _ _))
    exact ⟨⟨⟨hp1.1.le,hp1.2.le⟩,hmem'⟩,by simpa only [clampRect_eq A N (Z p t) hmem'] using (hZ p).2 t⟩
  have h0 : HasDerivAt (fun p=>Z p 0) (-κ*shootingH b a,0) 0 := by
    have he : (fun p=>Z p 0)=(fun p=>(shootingF b k a+p*(-κ*shootingH b a),a)) := by
      funext p
      rw [(hZ p).1]
      unfold shootingF
      congr 1; ring
    rw [he]
    have hh := ((hasDerivAt_const (0:ℝ) (shootingF b k a)).add ((hasDerivAt_id (0:ℝ)).mul_const (-κ*shootingH b a))).prodMk (hasDerivAt_const (0:ℝ) a)
    simpa only [id,one_mul,zero_add,Pi.add_apply] using hh
  exact finite_parameter_family_variation_continuous (paramShooting b H c k η κ χ) Z C ρ T L (-κ*shootingH b a,0)
    hc hcv hCD hρ hT hL hY (fun p hp t ht=>by simpa only [dist_eq_norm] using hLip p t ht) h0

end
end ViramelisIV
#print axioms ViramelisIV.finite_shooting_family_variation_continuous
