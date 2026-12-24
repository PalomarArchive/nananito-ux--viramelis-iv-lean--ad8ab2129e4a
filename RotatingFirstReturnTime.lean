module
public import RotatingQuarterTime

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem rotating_first_return_time_bounds (x y A B : ℝ→ℝ) (s lo hi L : ℝ)
    (hlo : 0<lo) (hs : x s=0 ∧ y s<0)
    (hcx : Continuous x) (hcy : Continuous y)
    (hA : ∀ t≥s, lo≤A t ∧ A t≤hi) (hB : ∀ t≥s, lo≤B t ∧ B t≤hi)
    (hbound : ∀ t≥s, |x t|≤L ∧ |y t|≤L)
    (hxd : ∀ t≥s, HasDerivAt x (A t*y t) t)
    (hyd : ∀ t≥s, HasDerivAt y (-B t*x t) t) :
    ∃ T>s, x T=0 ∧ y T<0 ∧
      (∀ t∈Ioo s T, ¬ (x t=0 ∧ y t<0)) ∧
      lo*(T-s)≤2*Real.pi ∧ 2*Real.pi≤hi*(T-s) := by
  obtain ⟨t₁,ht₁,hx₁,hy₁,_,hxs₁,hl₁,hh₁⟩:=rotating_quarter_time_bounds x y A B s lo hi L hlo hs hcx hcy hA hB
    (fun t ht=>le_trans (le_abs_self _) (hbound t ht).2) hxd hyd
  have hnxd : ∀ t≥s, HasDerivAt (fun u=>-x u) (A t*(-y t)) t := by
    intro t ht
    convert (hxd t ht).neg using 1; ring
  have hnyd : ∀ t≥s, HasDerivAt (fun u=>-y u) (B t*x t) t := by
    intro t ht
    convert (hyd t ht).neg using 1; ring
  obtain ⟨t₂,ht₂,hy₂,hx₂,hxs₂,_,hl₂,hh₂⟩:=rotating_quarter_time_bounds (fun u=>-y u) x B A t₁ lo hi L hlo
    ⟨by simp [hy₁],hx₁⟩ hcy.neg hcx (fun t ht=>hB t (le_trans ht₁.le ht))
    (fun t ht=>hA t (le_trans ht₁.le ht))
    (fun t ht=>le_trans (le_abs_self _) (hbound t (le_trans ht₁.le ht)).1)
    (fun t ht=>hnyd t (le_trans ht₁.le ht))
    (fun t ht=>by convert hxd t (le_trans ht₁.le ht) using 1; ring)
  obtain ⟨t₃,ht₃,hx₃,hy₃,_,hxs₃,hl₃,hh₃⟩:=rotating_quarter_time_bounds (fun u=>-x u) (fun u=>-y u) A B t₂ lo hi L hlo
    ⟨by simp [hx₂],hy₂⟩ hcx.neg hcy.neg
    (fun t ht=>hA t (by linarith)) (fun t ht=>hB t (by linarith))
    (fun t ht=>le_trans (neg_le_abs _) (hbound t (by linarith)).2)
    (fun t ht=>hnxd t (by linarith))
    (fun t ht=>by convert hnyd t (by linarith) using 1; ring)
  obtain ⟨t₄,ht₄,hy₄,hx₄,hxs₄,_,hl₄,hh₄⟩:=rotating_quarter_time_bounds y (fun u=>-x u) B A t₃ lo hi L hlo
    ⟨by linarith, hx₃⟩ hcy hcx.neg
    (fun t ht=>hB t (by linarith)) (fun t ht=>hA t (by linarith))
    (fun t ht=>le_trans (neg_le_abs _) (hbound t (by linarith)).1)
    (fun t ht=>by convert hyd t (by linarith) using 1; ring)
    (fun t ht=>by convert hnxd t (by linarith) using 1; ring)
  refine ⟨t₄,by linarith,by linarith,hy₄,?_,?_,?_⟩
  · intro t ht hret
    by_cases h₁:t≤t₁
    · linarith [hxs₁ t ⟨ht.1,h₁⟩,hret.1]
    by_cases h₂:t<t₂
    · linarith [hxs₂ t ⟨by linarith,h₂⟩,hret.1]
    by_cases he:t=t₂
    · rw [he] at hret
      linarith [hy₂,hret.2]
    by_cases h₃:t≤t₃
    · linarith [hxs₃ t ⟨lt_of_le_of_ne (le_of_not_gt h₂) (Ne.symm he),h₃⟩,hret.1]
    · linarith [hxs₄ t ⟨by linarith,ht.2⟩,hret.1]
  · nlinarith only [hl₁,hl₂,hl₃,hl₄]
  · nlinarith only [hh₁,hh₂,hh₃,hh₄]

end
end ViramelisIV
#print axioms ViramelisIV.rotating_first_return_time_bounds
