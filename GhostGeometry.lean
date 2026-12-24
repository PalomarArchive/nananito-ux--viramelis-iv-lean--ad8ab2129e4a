module
public import GhostArbitraryGap

@[expose] public section


namespace ViramelisIV
noncomputable section

def ghostPhysicalCenter (star z v0 δ : ℝ) (x : GhostPlane) : GhostPlane :=
  (z-star*v0+δ*(x.1-star*x.2),v0+δ*x.2)

theorem ghost_physical_projection (star z v0 δ lam : ℝ) (x y : GhostPlane) :
    ghostProjection lam (ghostPhysicalCenter star z v0 δ x+y)=
      z+(lam-star)*v0+δ*ghostProjection (lam-star) x+ghostProjection lam y := by
  unfold ghostProjection ghostPhysicalCenter
  simp only [Prod.fst_add,Prod.snd_add]
  ring

theorem finite_atoms_bound (l : List (ℝ×GhostPlane)) :
    ∃ B : ℝ, 0<B ∧ ∀ e∈l, |e.2.1|≤B ∧ |e.2.2|≤B := by
  induction l with
  | nil => exact ⟨1,by norm_num,by simp⟩
  | cons a l ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨B+|a.2.1|+|a.2.2|,by linarith [abs_nonneg a.2.1,abs_nonneg a.2.2],?_⟩
    intro e he
    rcases List.mem_cons.mp he with h'|h'
    · subst e
      exact ⟨by linarith [abs_nonneg a.2.2],by linarith [abs_nonneg a.2.1]⟩
    · have hh := h e h'
      exact ⟨by linarith [hh.1,abs_nonneg a.2.1,abs_nonneg a.2.2],
        by linarith [hh.2,abs_nonneg a.2.1,abs_nonneg a.2.2]⟩

theorem ghost_center_exists (star z : ℝ) (hs : 0≤star) (hz : 0<z ∧ z<1) :
    ∃ v0 : ℝ, 0<v0 ∧ v0<z-star*v0 ∧ z-star*v0<1 := by
  let v0 := z/(4*(1+star))
  have hd : 0<4*(1+star) := by linarith
  have hp : 0<v0 := div_pos hz.1 hd
  refine ⟨v0,hp,?_,?_⟩
  · have hh : v0*(1+star)=z/4 := by
      unfold v0
      field_simp [hd.ne',show 1+star≠0 by linarith]
    nlinarith [hz.1]
  · have hh := mul_nonneg hs hp.le
    linarith [hz.2]

theorem ghost_scale_exists (star z v0 B : ℝ) (hs : 0≤star) (hB : 0<B)
    (hv0 : 0<v0 ∧ v0<z-star*v0 ∧ z-star*v0<1) :
    ∃ δ ρ : ℝ, 0<δ ∧ 0<ρ ∧ ρ≤δ ∧ (1+star)*ρ=δ/4 ∧
      3*δ*(B*(1+star)+1)<v0 ∧
      3*δ*(B*(1+star)+1)<z-star*v0-v0 ∧
      3*δ*(B*(1+star)+1)<1-(z-star*v0) := by
  let S := min v0 (min (z-star*v0-v0) (1-(z-star*v0)))
  have hS : 0<S := lt_min hv0.1 (lt_min (by linarith [hv0.2.1]) (by linarith [hv0.2.2]))
  let R := B*(1+star)+1
  have hR : 0<R := by unfold R; positivity
  let δ := S/(6*R)
  have hδ : 0<δ := div_pos hS (by positivity)
  let ρ := δ/(4*(1+star))
  have hρ : 0<ρ := div_pos hδ (by linarith)
  have hρδ : ρ≤δ := by
    dsimp [ρ]
    apply (div_le_iff₀ (by linarith : 0<4*(1+star))).mpr
    nlinarith [mul_nonneg hδ.le hs]
  have hρeq : (1+star)*ρ=δ/4 := by
    unfold ρ
    field_simp [show 1+star≠0 by linarith]
  have hδR : 3*δ*R=S/2 := by
    unfold δ
    field_simp [hR.ne']
    ring
  have hS1 : S≤v0 := min_le_left _ _
  have hS2 : S≤z-star*v0-v0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hS3 : S≤1-(z-star*v0) := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨δ,ρ,hδ,hρ,hρδ,hρeq,?_,?_,?_⟩
  · change 3*δ*R<v0; linarith
  · change 3*δ*R<z-star*v0-v0; linarith
  · change 3*δ*R<1-(z-star*v0); linarith

theorem ghost_physical_triangle (star z v0 B δ : ℝ) (hs : 0≤star) (hB : 0<B) (hδ : 0<δ)
    (h1 : 3*δ*(B*(1+star)+1)<v0)
    (h2 : 3*δ*(B*(1+star)+1)<z-star*v0-v0)
    (h3 : 3*δ*(B*(1+star)+1)<1-(z-star*v0))
    (x y : GhostPlane) (hx : |x.1|≤B ∧ |x.2|≤B) (hy : |y.1|≤δ ∧ |y.2|≤δ) :
    let v := ghostPhysicalCenter star z v0 δ x+y
    0<v.2 ∧ v.2<v.1 ∧ v.1<1 := by
  have hx1 := abs_le.mp hx.1
  have hx2 := abs_le.mp hx.2
  have hy1 := abs_le.mp hy.1
  have hy2 := abs_le.mp hy.2
  let R := δ*(B*(1+star)+1)
  have hR : 0<R := by unfold R; positivity
  have h1' : 3*R<v0 := by unfold R; linarith
  have h2' : 3*R<z-star*v0-v0 := by unfold R; linarith
  have h3' : 3*R<1-(z-star*v0) := by unfold R; linarith
  have hxvpos : δ*x.2+y.2≤R := by
    unfold R
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hx2.2),
      mul_nonneg hδ.le (mul_nonneg hB.le hs)]
  have hxvneg : -R≤δ*x.2+y.2 := by
    unfold R
    nlinarith [mul_nonneg hδ.le (show 0≤B+x.2 by linarith [hx2.1]),
      mul_nonneg hδ.le (mul_nonneg hB.le hs)]
  have hxu : δ*(x.1-star*x.2)+y.1≤R := by
    unfold R
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hx1.2),
      mul_nonneg (mul_nonneg hδ.le hs) (show 0≤B+x.2 by linarith [hx2.1])]
  have hxun : -R≤δ*(x.1-star*x.2)+y.1 := by
    unfold R
    nlinarith [mul_nonneg hδ.le (show 0≤B+x.1 by linarith [hx1.1]),
      mul_nonneg (mul_nonneg hδ.le hs) (sub_nonneg.mpr hx2.2)]
  dsimp [ghostPhysicalCenter]
  change 0<v0+δ*x.2+y.2 ∧ v0+δ*x.2+y.2<z-star*v0+δ*(x.1-star*x.2)+y.1 ∧
    z-star*v0+δ*(x.1-star*x.2)+y.1<1
  exact ⟨by linarith,by linarith,by linarith⟩

theorem ghost_seed_margin (star δ ρ : ℝ) (hs : 0≤star) (hδ : 0<δ)
    (hρ : (1+star)*ρ=δ/4) (y : GhostPlane) (hy : |y.1|≤ρ ∧ |y.2|≤ρ) :
    δ*(-1/2)+ghostProjection star y<0 ∧ ¬ δ*(1/2)+ghostProjection star y<0 := by
  unfold ghostProjection
  have h1 := abs_le.mp hy.1
  have h2 := abs_le.mp hy.2
  have upper : y.1+star*y.2≤δ/4 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr h2.2)]
  have lower : -δ/4≤y.1+star*y.2 := by nlinarith [mul_nonneg hs (show 0≤y.2+ρ by linarith [h2.1])]
  exact ⟨by linarith,by linarith⟩

end
end ViramelisIV
#print axioms ViramelisIV.ghost_physical_projection
#print axioms ViramelisIV.finite_atoms_bound
#print axioms ViramelisIV.ghost_center_exists
#print axioms ViramelisIV.ghost_scale_exists
#print axioms ViramelisIV.ghost_physical_triangle
#print axioms ViramelisIV.ghost_seed_margin
