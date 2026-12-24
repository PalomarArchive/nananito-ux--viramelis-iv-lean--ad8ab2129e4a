module
public import SaddleParameterBox
public import TripleAncientDerivative

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem saddle_full_parameter_variation_exists (a b H c k η κ χ : ℝ)
    (hb : 0<b ∧ b<1) (hk : k<shootingK0 b) (hk1 : k<1)
    (hn : 0<shootingN a k ∧ shootingN a k<b) (hη : 0<η) (hg : 0<shootingG b H c η (shootingN a k)) :
    let n:=shootingN a k
    let y0:=1/(shootingSlope b k n+shootingG b H c η n)
    let F:=saddleFamilyField a b H c k η κ χ
    ∃ ρ ε r,0<ρ ∧ 0<ε ∧ ε<1 ∧ 0<r ∧ r<y0 ∧
      ∃ (Y : ℝ→ℝ→ℝ) (V : ℝ→ℝ) (B L β : ℝ),
        0≤L ∧ 0<β ∧
        (∀ z∈regularParameterBox ρ ε (y0-r) (y0+r),ContDiffAt ℝ 1 F z) ∧
        (∀ p∈Icc (-ρ) ρ,∀ q∈Icc (-ρ) ρ,∀ t<0,|Y p t-Y q t|≤L*|p-q|) ∧
        (∀ p∈Icc (-ρ) ρ,∀ u∈Icc 0 ε,∀ y∈Icc (y0-r) (y0+r),∀ z∈Icc (y0-r) (y0+r),
          (y-z)*(F (p,u,y)-F (p,u,z))≤ -β*(y-z)^2) ∧
        (∀ p∈Icc (-ρ) ρ,(∀ t≤0,Y p t∈Icc (y0-r) (y0+r)) ∧
          ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t) ∧
        0≤B ∧ (∀ t<0,|V t|≤B) ∧
        (∀ t<0,HasDerivAt (fun p=>Y p t) (V t) 0) ∧
        ∀ t<0,HasDerivAt V
          (partialY F 0 (ε*Real.exp t) (Y 0 t)*V t+partialP F 0 (ε*Real.exp t) (Y 0 t)) t := by
  dsimp only
  let n:=shootingN a k
  let y0:=1/(shootingSlope b k n+shootingG b H c η n)
  let α:=shootingSlope b k n/shootingG b H c η n+1
  let F:=saddleFamilyField a b H c k η κ χ
  obtain ⟨ρ,ε,r,hρ,hε,hε1,hr,hr0,hα,hCD,hD,hwall,hcon⟩ :=
    saddle_family_common_box a b H c k η κ χ hb hk hk1 hn hη hg
  have hab : y0-r<y0+r := by linarith
  obtain ⟨Y,L,hL,hY,hLip⟩ := triple_ancient_family F ρ ε (y0-r) (y0+r) (α/2) y0 hρ hε hab
    (by linarith) ⟨by linarith,by linarith⟩ hCD hD hwall
  obtain ⟨V,B,hB,hVB,hVp,hVd⟩ := triple_ancient_derivative F Y ρ ε (y0-r) (y0+r) (α/2) L
    hρ hε (by linarith) hL hCD hD hY hLip
  exact ⟨ρ,ε,r,hρ,hε,hε1,hr,hr0,Y,V,B,L,α/2,hL,by linarith,hCD,hLip,hcon,hY,hB,hVB,hVp,hVd⟩

end
end ViramelisIV
#print axioms ViramelisIV.saddle_full_parameter_variation_exists
