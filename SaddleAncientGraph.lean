module
public import SaddleActualBox
public import RegularBoxGlobal
public import AncientSolutionExistence

@[expose] public section


open Set Filter
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem saddle_ancient_graph_exists (b n l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (hl : 0<l ∧ l<n ∧ n<b) (hk : k<shootingK0 b)
    (hη : 0<η) (hf : activeF b H c l=0) :
    let y0:=1/(shootingSlope b k n+shootingG b H c η n)
    ∃ ε r,0<ε ∧ ε<1 ∧ 0<r ∧ r<y0 ∧
      ∃ y : ℝ→ℝ,(∀ t≤0,y t∈Icc (y0-r) (y0+r)) ∧
        (∀ t<0,HasDerivAt y (saddleRegularField b n H c k η (ε*Real.exp t) (y t)) t) ∧
        (∀ t≤0,l<n-ε*Real.exp t*y t ∧ n-ε*Real.exp t*y t<b) := by
  dsimp only
  let y0:=1/(shootingSlope b k n+shootingG b H c η n)
  let α:=shootingSlope b k n/shootingG b H c η n+1
  let G:=saddleRegularField b n H c k η
  obtain ⟨ε,r,hε,hε1,hr,hr0,hα,hgeo,hwall,hcon⟩ := saddle_actual_contracting_box b n l H c k η hb hl hk hη hf
  let a:=y0-r
  let d:=y0+r
  have had : a<d := by unfold a d; linarith
  have hCD : ContDiffOn ℝ 1 (fun z:ℝ×ℝ=>((1:ℝ),G (ε*z.1) z.2)) (Icc (0:ℝ) 1 ×ˢ Icc a d) := by
    intro z hz
    have hu : ε*z.1∈Icc 0 ε := ⟨mul_nonneg hε.le hz.1.1,by nlinarith [mul_le_mul_of_nonneg_left hz.1.2 hε.le]⟩
    have hh := hgeo (ε*z.1) hu z.2 hz.2
    have hCD' := saddle_regular_field_contDiffAt b n H c k η (ε*z.1) z.2 hl.2.2
      ⟨lt_trans hl.1 hh.1,hh.2.1⟩ hb.2 hη hh.2.2.ne'
    have hJ : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>(ε*z.1,z.2)) z := by fun_prop
    have hG' := hCD'.comp z hJ
    have hG : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>G (ε*z.1) z.2) z := hG'
    have hV : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>((1:ℝ),G (ε*z.1) z.2)) z := (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ×ℝ=>(1:ℝ)) z).prodMk hG
    exact hV.contDiffWithinAt
  obtain ⟨K,hLip,hglobal⟩ := regular_box_global_scalar G ε a d had.le hε hCD
  let F:=fun t y=>G (ε*Real.exp (min t 0)) (clampReal a d y)
  have hu (t : ℝ) (ht : t≤0) : ε*Real.exp (min t 0)∈Icc 0 ε := by
    rw [min_eq_left ht]
    exact ⟨mul_nonneg hε.le (Real.exp_pos _).le,by
      have hh := Real.exp_le_exp.mpr ht
      rw [Real.exp_zero] at hh
      nlinarith [mul_le_mul_of_nonneg_left hh hε.le]⟩
  have hwall' : ∀ t≤0,0<F t a ∧ F t d<0 := by
    intro t ht
    have hh:=hwall (ε*Real.exp (min t 0)) (hu t ht)
    unfold F
    rw [clampReal_eq a d a ⟨le_rfl,had.le⟩,clampReal_eq a d d ⟨had.le,le_rfl⟩]
    exact hh
  have hcon' : ∀ t≤0,∀ p∈Icc a d,∀ q∈Icc a d,(p-q)*(F t p-F t q)≤ -(α/2)*(p-q)^2 := by
    intro t ht p hp q hq
    unfold F
    rw [clampReal_eq a d p hp,clampReal_eq a d q hq]
    exact hcon _ (hu t ht) p hp q hq
  have hy0 : y0∈Ioo a d := by unfold a d; exact ⟨by linarith,by linarith⟩
  obtain ⟨y,hy,hyd⟩ := ancient_bounded_solution_exists F 0 a d (α/2) y0 K had (by linarith) hy0 hwall' hcon' hLip hglobal
  refine ⟨ε,r,hε,hε1,hr,hr0,y,hy,?_,?_⟩
  · intro t ht
    have hh:=hyd t ht
    unfold F at hh
    rw [min_eq_left ht.le,clampReal_eq a d (y t) (hy t ht.le)] at hh
    exact hh
  · intro t ht
    have hh:=hgeo (ε*Real.exp (min t 0)) (hu t ht) (y t) (hy t ht)
    rw [min_eq_left ht] at hh
    exact ⟨hh.1,hh.2.1⟩

end
end ViramelisIV
#print axioms ViramelisIV.saddle_ancient_graph_exists
