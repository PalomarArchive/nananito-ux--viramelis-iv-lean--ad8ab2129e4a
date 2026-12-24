module
public import RotatingQuarter

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem rotating_four_crossings (x y A B : ℝ→ℝ) (s δ L : ℝ)
    (hδ : 0<δ) (hs : x s=0 ∧ y s<0)
    (hcx : Continuous x) (hcy : Continuous y)
    (hA : ∀ t≥s, δ≤A t) (hB : ∀ t≥s, δ≤B t)
    (hbound : ∀ t≥s, |x t|≤L ∧ |y t|≤L)
    (hxd : ∀ t≥s, HasDerivAt x (A t*y t) t)
    (hyd : ∀ t≥s, HasDerivAt y (-B t*x t) t) :
    ∃ t₁ t₂ t₃ t₄, s<t₁ ∧ t₁<t₂ ∧ t₂<t₃ ∧ t₃<t₄ ∧
      x t₁<0 ∧ y t₁=0 ∧
      x t₂=0 ∧ 0<y t₂ ∧
      0<x t₃ ∧ y t₃=0 ∧
      x t₄=0 ∧ y t₄<0 := by
  obtain ⟨t₁,ht₁,hx₁,hy₁⟩ := rotating_quarter_crossing x y A B s δ L hδ hs hcx hcy hA hB
    (fun t ht=>le_trans (le_abs_self _) (hbound t ht).2) hxd hyd
  have hnxd : ∀ t≥s, HasDerivAt (fun u=>-x u) (A t*(-y t)) t := by
    intro t ht
    convert (hxd t ht).neg using 1; ring
  have hnyd : ∀ t≥s, HasDerivAt (fun u=>-y u) (B t*x t) t := by
    intro t ht
    convert (hyd t ht).neg using 1; ring
  obtain ⟨t₂,ht₂,hy₂,hx₂⟩ := rotating_quarter_crossing (fun u=>-y u) x B A t₁ δ L hδ
    ⟨by simp [hy₁],hx₁⟩ hcy.neg hcx (fun t ht=>hB t (le_trans ht₁.le ht))
    (fun t ht=>hA t (le_trans ht₁.le ht))
    (fun t ht=>le_trans (le_abs_self _) (hbound t (le_trans ht₁.le ht)).1)
    (fun t ht=>hnyd t (le_trans ht₁.le ht))
    (fun t ht=>by convert hxd t (le_trans ht₁.le ht) using 1; ring)
  obtain ⟨t₃,ht₃,hx₃,hy₃⟩ := rotating_quarter_crossing (fun u=>-x u) (fun u=>-y u) A B t₂ δ L hδ
    ⟨by simp [hx₂],hy₂⟩ hcx.neg hcy.neg
    (fun t ht=>hA t (by linarith)) (fun t ht=>hB t (by linarith))
    (fun t ht=>le_trans (neg_le_abs _) (hbound t (by linarith)).2)
    (fun t ht=>hnxd t (by linarith))
    (fun t ht=>by convert hnyd t (by linarith) using 1; ring)
  obtain ⟨t₄,ht₄,hy₄,hx₄⟩ := rotating_quarter_crossing y (fun u=>-x u) B A t₃ δ L hδ
    ⟨by linarith,hx₃⟩ hcy hcx.neg
    (fun t ht=>hB t (by linarith)) (fun t ht=>hA t (by linarith))
    (fun t ht=>le_trans (neg_le_abs _) (hbound t (by linarith)).1)
    (fun t ht=>by convert hyd t (by linarith) using 1; ring)
    (fun t ht=>by convert hnxd t (by linarith) using 1; ring)
  exact ⟨t₁,t₂,t₃,t₄,ht₁,ht₂,ht₃,ht₄,hx₁,hy₁,hx₂,by linarith,by linarith,by linarith,by linarith,hy₄⟩

end
end ViramelisIV
#print axioms ViramelisIV.rotating_four_crossings
