module
public import AncientPerturbation

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

theorem ancient_linear_bounded_unique (A D v w : ℝ→ℝ) (T β B C : ℝ)
    (hβ : 0<β) (_hB : 0≤B) (_hC : 0≤C)
    (hA : ∀ t<T,A t≤ -β)
    (hvB : ∀ t<T,|v t|≤B) (hwB : ∀ t<T,|w t|≤C)
    (hv : ∀ t<T,HasDerivAt v (A t*v t+D t) t)
    (hw : ∀ t<T,HasDerivAt w (A t*w t+D t) t) :
    ∀ t<T,v t=w t := by
  let d:=fun t=>(v t-w t)^2
  have hb : ∀ t<T,d t≤(B+C)^2 := by
    intro t ht
    have hh : |v t-w t|≤B+C := (abs_sub _ _).trans (add_le_add (hvB t ht) (hwB t ht))
    unfold d
    calc (v t-w t)^2=|v t-w t|^2 := by rw [sq_abs]
         _≤(B+C)^2 := by gcongr
  have hd : ∀ t<T,∃ z,HasDerivAt d z t ∧ z≤ -(2*β)*(d t-0) := by
    intro t ht
    have hdiff : HasDerivAt (fun t=>v t-w t) (A t*(v t-w t)) t := by
      convert (hv t ht).sub (hw t ht) using 1 <;> ring
    have hh:=hdiff.pow 2
    refine ⟨2*A t*d t,?_,?_⟩
    · convert hh using 1 <;> simp [d] <;> ring
    · have hp:=mul_nonpos_of_nonpos_of_nonneg (show A t+β≤0 by linarith [hA t ht]) (sq_nonneg (v t-w t))
      dsimp [d]
      nlinarith
  have hz:=ancient_forced_dissipation_bound d T (2*β) 0 ((B+C)^2) (by linarith) hb hd
  intro t ht
  have hh:=hz t ht
  dsimp [d] at hh
  nlinarith [sq_nonneg (v t-w t)]

end
end ViramelisIV
#print axioms ViramelisIV.ancient_linear_bounded_unique
