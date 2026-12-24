module
public import AncientLinearUnique

@[expose] public section

open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ancient_linear_forcing_bound (A E v : ℝ→ℝ) (T β B R : ℝ)
    (hβ : 0<β) (_hB : 0≤B) (hR : 0≤R)
    (hA : ∀ t<T,A t≤ -β) (hE : ∀ t<T,|E t|≤R)
    (hvB : ∀ t<T,|v t|≤B)
    (hv : ∀ t<T,HasDerivAt v (A t*v t+E t) t) :
    ∀ t<T,|v t|≤R/β := by
  let d:=fun t=>(v t)^2
  have hb : ∀ t<T,d t≤B^2 := by
    intro t ht
    unfold d
    calc (v t)^2=|v t|^2 := by rw [sq_abs]
         _≤B^2 := by gcongr; exact hvB t ht
  have hd : ∀ t<T,∃ z,HasDerivAt d z t ∧ z≤ -β*(d t-(R/β)^2) := by
    intro t ht
    have hh:=(hv t ht).pow 2
    refine ⟨2*v t*(A t*v t+E t),?_,?_⟩
    · convert hh using 1
      ring
    · have h1 := mul_nonpos_of_nonpos_of_nonneg (show A t+β≤0 by linarith [hA t ht]) (sq_nonneg (v t))
      have h2 : v t*E t≤|v t| *R := calc
        _ ≤ |v t*E t| := le_abs_self _
        _ = |v t| *|E t| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hE t ht) (abs_nonneg _)
      have h3 := mul_nonneg hβ.le (sq_nonneg (|v t|-R/β))
      have hr : β*(R/β)=R := by field_simp
      have h4 : β*(|v t|)^2=β*(v t)^2 := by rw [sq_abs]
      dsimp [d]
      nlinarith only [h1,h2,h3,congrArg (fun x:ℝ=>x*|v t|) hr,h4]
  have hz:=ancient_forced_dissipation_bound d T β ((R/β)^2) (B^2) hβ hb hd
  intro t ht
  have hh:=hz t ht
  dsimp [d] at hh
  have ha : 0≤R/β := div_nonneg hR hβ.le
  have habs : |v t|^2≤(R/β)^2 := by simpa only [sq_abs] using hh
  nlinarith [abs_nonneg (v t)]

theorem ancient_linear_stability (A A' E E' v w : ℝ→ℝ) (T β B C R H : ℝ)
    (hβ : 0<β) (hB : 0≤B) (hC : 0≤C) (hR : 0≤R) (hH : 0≤H)
    (hA : ∀ t<T,A t≤ -β) (hAA : ∀ t<T,|A t-A' t|≤R)
    (hEE : ∀ t<T,|E t-E' t|≤H)
    (hvB : ∀ t<T,|v t|≤B) (hwB : ∀ t<T,|w t|≤C)
    (hv : ∀ t<T,HasDerivAt v (A t*v t+E t) t)
    (hw : ∀ t<T,HasDerivAt w (A' t*w t+E' t) t) :
    ∀ t<T,|v t-w t|≤(R*C+H)/β := by
  let d:=fun t=>v t-w t
  let G:=fun t=>(A t-A' t)*w t+(E t-E' t)
  have hG : ∀ t<T,|G t|≤R*C+H := by
    intro t ht
    unfold G
    calc |(A t-A' t)*w t+(E t-E' t)|≤|(A t-A' t)*w t|+|E t-E' t| := abs_add_le _ _
         _ ≤ R*C+H := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul (hAA t ht) (hwB t ht) (abs_nonneg _) hR) (hEE t ht)
  have hd : ∀ t<T,HasDerivAt d (A t*d t+G t) t := by
    intro t ht
    convert (hv t ht).sub (hw t ht) using 1
    dsimp [d,G]
    ring
  exact ancient_linear_forcing_bound A G d T β (B+C) (R*C+H) hβ (add_nonneg hB hC) (by positivity) hA hG
    (fun t ht=>(abs_sub _ _).trans (add_le_add (hvB t ht) (hwB t ht))) hd

end
end ViramelisIV
#print axioms ViramelisIV.ancient_linear_forcing_bound
#print axioms ViramelisIV.ancient_linear_stability
