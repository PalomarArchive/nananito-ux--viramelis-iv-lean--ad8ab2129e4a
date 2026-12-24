module
public import GlobalODE

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

def clampReal (a b x : ℝ) : ℝ := max a (min b x)
def clampRect (a b : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (clampReal 0 1 z.1,clampReal a b z.2)

theorem clampReal_mem (a b x : ℝ) (hab : a≤b) : clampReal a b x∈Icc a b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem clampReal_eq (a b x : ℝ) (hx : x∈Icc a b) : clampReal a b x=x := by
  unfold clampReal
  rw [min_eq_right hx.2,max_eq_right hx.1]

theorem clampReal_lipschitz (a b : ℝ) : LipschitzWith 1 (clampReal a b) := by
  have ha : LipschitzWith 1 (fun _ : ℝ=>a) := LipschitzWith.of_dist_le_mul (by intro x y; simp)
  have hb : LipschitzWith 1 (fun _ : ℝ=>b) := LipschitzWith.of_dist_le_mul (by intro x y; simp)
  have hi : LipschitzWith 1 (fun x : ℝ=>x) := LipschitzWith.of_dist_le_mul (by intro x y; simp)
  change LipschitzWith 1 (fun x : ℝ=>max a (min b x))
  simpa only [max_self] using ha.max (hb.min hi)

theorem clampRect_lipschitz (a b : ℝ) : LipschitzWith 1 (clampRect a b) := by
  have hfst : LipschitzWith 1 (fun z : ℝ×ℝ=>z.1) :=
    LipschitzWith.of_dist_le_mul (by intro x y; simp only [NNReal.coe_one,one_mul,Prod.dist_eq]; exact le_max_left _ _)
  have hsnd : LipschitzWith 1 (fun z : ℝ×ℝ=>z.2) :=
    LipschitzWith.of_dist_le_mul (by intro x y; simp only [NNReal.coe_one,one_mul,Prod.dist_eq]; exact le_max_right _ _)
  change LipschitzWith 1 (fun z : ℝ×ℝ=>(clampReal 0 1 z.1,clampReal a b z.2))
  simpa only [one_mul,max_self,Function.comp_def] using ((clampReal_lipschitz 0 1).comp hfst).prodMk ((clampReal_lipschitz a b).comp hsnd)

theorem clampRect_mem (a b : ℝ) (hab : a≤b) (z : ℝ×ℝ) :
    clampRect a b z∈Icc (0:ℝ) 1 ×ˢ Icc a b :=
  ⟨clampReal_mem 0 1 z.1 (by norm_num),clampReal_mem a b z.2 hab⟩

theorem clampRect_eq (a b : ℝ) (z : ℝ×ℝ) (hz : z∈Icc (0:ℝ) 1 ×ˢ Icc a b) : clampRect a b z=z := by
  unfold clampRect
  rw [clampReal_eq 0 1 z.1 hz.1,clampReal_eq a b z.2 hz.2]

theorem clampRect_extension (F : ℝ×ℝ→ℝ×ℝ) (a b : ℝ) (hab : a≤b)
    (hF : ContDiffOn ℝ 1 F (Icc (0:ℝ) 1 ×ˢ Icc a b)) :
    ∃ (K L : ℝ≥0),
      LipschitzWith K (F ∘ clampRect a b) ∧ ∀ z,‖(F ∘ clampRect a b) z‖≤(L:ℝ) := by
  let S:= Icc (0:ℝ) 1 ×ˢ Icc a b
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ S := (convex_Icc 0 1).prod (convex_Icc a b)
  obtain ⟨K,hK⟩ := hF.exists_lipschitzOnWith (by norm_num) hconv hc
  have hLip : LipschitzWith K (F ∘ clampRect a b) := by
    have hh := hK.comp (clampRect_lipschitz a b).lipschitzOnWith
      (show MapsTo (clampRect a b) univ S from fun z hz=>clampRect_mem a b hab z)
    simpa only [mul_one,lipschitzOnWith_univ] using hh
  have hca := hc.image_of_continuousOn hF.continuousOn.norm
  obtain ⟨L,hL⟩ := hca.bddAbove
  refine ⟨K, (max L 0).toNNReal,hLip,?_⟩
  intro z
  have hh := hL ⟨clampRect a b z,clampRect_mem a b hab z,rfl⟩
  have hL0 : 0≤max L 0 := le_max_right _ _
  rw [Real.toNNReal_of_nonneg hL0]
  exact le_trans hh (le_max_left _ _)

def shootingVector (b H c k η : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (X z.1*shootingG b H c η z.2,shootingF b k z.2-z.1)

theorem shootingVector_contDiffOn (b H c k η a n : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a) (hn : n<b) (hη : 0<η) :
    ContDiffOn ℝ 1 (shootingVector b H c k η) (Icc (0:ℝ) 1 ×ˢ Icc a n) := by
  intro z hz
  have hm : 0<z.2 ∧ z.2<b := ⟨lt_of_lt_of_le ha hz.2.1,lt_of_le_of_lt hz.2.2 hn⟩
  have hF : ContDiffAt ℝ 1 (shootingF b k) z.2 := by
    have hnum : ContDiffAt ℝ 1 (fun m:ℝ=>m) z.2 := contDiffAt_id
    have hden : ContDiffAt ℝ 1 (fun m:ℝ=>b-m) z.2 := by fun_prop
    have hH := hnum.div hden (sub_ne_zero.mpr hm.2.ne')
    exact contDiffAt_const.add (contDiffAt_const.mul hH)
  have hG : ContDiffAt ℝ 1 (shootingG b H c η) z.2 := by
    have hnum : ContDiffAt ℝ 1 (activeF b H c) z.2 := by unfold activeF; fun_prop
    have hden : ContDiffAt ℝ 1 (fun m:ℝ=>η*M m*(b-m)) z.2 := by unfold M; fun_prop
    exact hnum.div hden (by unfold M; exact (mul_pos (mul_pos hη (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb.2)))) (sub_pos.mpr hm.2)).ne')
  have hX : ContDiffAt ℝ 1 X z.1 := by unfold X; fun_prop
  exact (((hX.comp z contDiffAt_fst).mul (hG.comp z contDiffAt_snd)).prodMk
    ((hF.comp z contDiffAt_snd).sub contDiffAt_fst)).contDiffWithinAt

end
end ViramelisIV
#print axioms ViramelisIV.clampReal_mem
#print axioms ViramelisIV.clampReal_eq
#print axioms ViramelisIV.clampReal_lipschitz
#print axioms ViramelisIV.clampRect_lipschitz
#print axioms ViramelisIV.clampRect_mem
#print axioms ViramelisIV.clampRect_eq
#print axioms ViramelisIV.clampRect_extension
#print axioms ViramelisIV.shootingVector_contDiffOn
