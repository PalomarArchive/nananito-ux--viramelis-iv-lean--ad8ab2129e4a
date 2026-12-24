module
public import Mathlib.Analysis.ODE.Gronwall
public import JointClampFamily
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem joint_clamp_base_match (F : ShootingFullParams×(ℝ×ℝ)→(ℝ×ℝ)) (p0 : ShootingFullParams)
    (a b T : ℝ) (Y W : ℝ→(ℝ×ℝ)) (hab : a≤b)
    (hCD : ∀ z∈Icc (0:ℝ) 1 ×ˢ Icc a b,ContDiffAt ℝ 1 F (p0,z))
    (hY : ∀ t,HasDerivAt Y (F (p0,clampRect a b (Y t))) t)
    (hW : ∀ t∈Icc 0 T,W t∈Icc (0:ℝ) 1 ×ˢ Icc a b ∧ HasDerivAt W (F (p0,W t)) t)
    (h0 : Y 0=W 0) : ∀ t∈Icc 0 T,Y t=W t := by
  let G:=fun z=>F (p0,z)
  have hc : ContDiffOn ℝ 1 G (Icc (0:ℝ) 1 ×ˢ Icc a b) := by
    intro z hz
    have hh : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>(p0,z)) z := by fun_prop
    exact ((hCD z hz).comp z hh).contDiffWithinAt
  obtain ⟨K,L,hLip,hB⟩:=clampRect_extension G a b hab hc
  let V:=G ∘ clampRect a b
  have hw : ∀ t∈Icc 0 T,HasDerivAt W (V (W t)) t := by
    intro t ht
    simpa only [V,G,Function.comp_apply,clampRect_eq a b (W t) (hW t ht).1] using (hW t ht).2
  intro t ht
  have hh:=dist_le_of_approx_trajectories_ODE
    (v:=fun _ z=>V z) (f:=Y) (g:=W) (f':=fun t=>V (Y t)) (g':=fun t=>V (W t))
    (a:=0) (b:=T) (K:=K) (εf:=0) (εg:=0) (δ:=0) (fun _=>hLip)
    (fun u hu=>(hY u).continuousAt.continuousWithinAt) (fun u hu=>(hY u).hasDerivWithinAt) (fun u hu=>by simp)
    (fun u hu=>(hw u hu).continuousAt.continuousWithinAt) (fun u hu=>(hw u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (fun u hu=>by simp) (by rw [h0,dist_self]) t ht
  have he : gronwallBound 0 (K:ℝ) (0+0) (t-0)=0 := by unfold gronwallBound; split_ifs <;> simp
  rw [he] at hh
  exact dist_le_zero.mp hh

theorem joint_clamp_shrink_to_physical (F : ShootingFullParams×(ℝ×ℝ)→(ℝ×ℝ)) (I : ShootingFullParams→(ℝ×ℝ))
    (p0 : ShootingFullParams) (W : ℝ→(ℝ×ℝ)) (ρ a b T : ℝ)
    (hρ : 0<ρ) (hab : a<b) (hT : 0<T)
    (hCD : ∀ z∈closedBall p0 ρ ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc a b),ContDiffAt ℝ 1 F z)
    (hI : ∀ p∈closedBall p0 ρ,ContDiffAt ℝ 1 I p)
    (hW0 : W 0=I p0)
    (hW : ∀ t∈Icc 0 T,W t∈Ioo (0:ℝ) 1 ×ˢ Ioo a b ∧ HasDerivAt W (F (p0,W t)) t) :
    ∃ (Y : ShootingFullParams→ℝ→(ℝ×ℝ)) (r L : ℝ),0<r ∧ r≤ρ ∧ 0≤L ∧
      (∀ t∈Icc 0 T,Y p0 t=W t) ∧
      (∀ p∈closedBall p0 r,Y p 0=I p) ∧
      (∀ p∈closedBall p0 r,∀ t∈Icc 0 T,Y p t∈Ioo (0:ℝ) 1 ×ˢ Ioo a b ∧ HasDerivAt (Y p) (F (p,Y p t)) t) ∧
      ∀ p∈closedBall p0 r,∀ q∈closedBall p0 r,∀ t∈Icc 0 T,dist (Y p t) (Y q t)≤L*dist p q := by
  obtain ⟨Y,L,hL,hY,hLip⟩:=joint_clamp_family_lipschitz F I p0 ρ a b T hρ hab.le hT.le hCD hI
  have hp0 : p0∈closedBall p0 ρ := mem_closedBall_self hρ.le
  let S:= Icc (0:ℝ) 1 ×ˢ Icc a b
  let U:= Ioo (0:ℝ) 1 ×ˢ Ioo a b
  have hsub : U⊆S := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hW' : ∀ t∈Icc 0 T,W t∈S ∧ HasDerivAt W (F (p0,W t)) t := fun t ht=>⟨hsub (hW t ht).1,(hW t ht).2⟩
  have hmatch := joint_clamp_base_match F p0 a b T (Y p0) W hab.le (fun z hz=>hCD (p0,z) ⟨hp0,hz⟩)
    (hY p0 hp0).2 hW' ((hY p0 hp0).1.trans hW0.symm)
  have hWC : ContinuousOn W (Icc 0 T) := fun t ht=>(hW t ht).2.continuousAt.continuousWithinAt
  have hcompact : IsCompact (W '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hWC
  have hWU : W '' Icc 0 T⊆U := by rintro x ⟨t,ht,rfl⟩; exact (hW t ht).1
  obtain ⟨δ,hδ,hδU⟩:=hcompact.exists_thickening_subset_open (isOpen_Ioo.prod isOpen_Ioo) hWU
  let r:=min ρ (δ/(2*(L+1)))
  have hr : 0<r := lt_min hρ (div_pos hδ (by positivity))
  have hrρ : r≤ρ := min_le_left _ _
  have hs : closedBall p0 r⊆closedBall p0 ρ := closedBall_subset_closedBall hrρ
  have hYstate (p : ShootingFullParams) (hp : p∈closedBall p0 r) (t : ℝ) (ht : t∈Icc 0 T) : Y p t∈U := by
    apply hδU
    apply mem_thickening_iff.mpr
    refine ⟨W t,⟨t,ht,rfl⟩,?_⟩
    rw [←hmatch t ht]
    have hh:=hLip p (hs hp) p0 hp0 t ht
    have hdist:=mem_closedBall.mp hp
    have hm : r≤δ/(2*(L+1)) := min_le_right _ _
    have hR : 0≤r := hr.le
    have he : (δ/(2*(L+1)))*(2*(L+1))=δ := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hdist hL,mul_le_mul_of_nonneg_right hm hL,
       mul_pos hδ (show 0<(1:ℝ) by norm_num)]
  refine ⟨Y,r,L,hr,hrρ,hL,hmatch,(fun p hp=>(hY p (hs hp)).1),?_,?_⟩
  · intro p hp t ht
    have hstate:=hYstate p hp t ht
    exact ⟨hstate,by simpa only [clampRect_eq a b (Y p t) (hsub hstate)] using (hY p (hs hp)).2 t⟩
  · intro p hp q hq t ht
    exact hLip p (hs hp) q (hs hq) t ht

end
end ViramelisIV
#print axioms ViramelisIV.joint_clamp_base_match
#print axioms ViramelisIV.joint_clamp_shrink_to_physical
