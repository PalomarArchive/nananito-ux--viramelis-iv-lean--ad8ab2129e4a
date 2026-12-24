module
public import SaddleAncientGraph

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem bounded_forward_repulsion_zero (d : ℝ→ℝ) (s κ B : ℝ)
    (hκ : 0<κ) (hstate : ∀ t≥s,0≤d t ∧ d t≤B)
    (hd : ∀ t≥s,∃ v,HasDerivAt d v t ∧ κ*d t≤v) :
    ∀ t≥s,d t=0 := by
  intro t ht
  by_contra hn
  have htpos : 0<d t := lt_of_le_of_ne (hstate t ht).1 (Ne.symm hn)
  have hc : ContinuousOn d (Ici s) := by
    intro u hu
    obtain ⟨v,hv,_⟩ := hd u hu
    exact hv.continuousAt.continuousWithinAt
  have hmono : MonotoneOn d (Ici s) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with he|he
    · rw [he]
    · have hcont:=hc.mono (show Icc a b⊆Ici s from fun _ hz=>le_trans ha hz.1)
      have hd' : ∀ u∈Ioo a b,HasDerivAt d (deriv d u) u := by
        intro u hu
        obtain ⟨v,hv,_⟩ := hd u (le_trans ha hu.1.le)
        rw [hv.deriv]; exact hv
      have hh := derivative_nonpositive_endpoint (fun u=>-d u) (fun u=>-deriv d u) a b he hcont.neg
        (fun u hu=>(hd' u hu).neg) (fun u hu=>by
          obtain ⟨v,hv,hv'⟩ := hd u (le_trans ha hu.1.le)
          rw [hv.deriv]
          exact neg_nonpos.mpr (le_trans (mul_nonneg hκ.le (hstate u (le_trans ha hu.1.le)).1) hv'))
      linarith
  let e:=κ*d t
  have he : 0<e := mul_pos hκ htpos
  let U:=t+(B+1)/e
  have htU : t<U := by unfold U; linarith [div_pos (show 0<B+1 by linarith [(hstate t ht).2,htpos]) he]
  have h' : ∀ u∈Ioo t U,HasDerivAt d (deriv d u) u := by
    intro u hu
    obtain ⟨v,hv,_⟩ := hd u (le_trans ht hu.1.le)
    rw [hv.deriv]; exact hv
  have hge : ∀ u∈Ioo t U,e≤deriv d u := by
    intro u hu
    obtain ⟨v,hv,hv'⟩ := hd u (le_trans ht hu.1.le)
    rw [hv.deriv]
    exact le_trans (mul_le_mul_of_nonneg_left (hmono ht (le_trans ht hu.1.le) hu.1.le) hκ.le) hv'
  have hh := right_deriv_lower_bound d (fun u=>deriv d u) t U e htU.le
    (hc.mono (show Icc t U⊆Ici s from fun _ hz=>le_trans ht hz.1))
    (fun u hu=>(h' u hu).hasDerivWithinAt) hge
  have heq : e*(U-t)=B+1 := by unfold U; field_simp [he.ne']; ring
  nlinarith [(hstate U (le_trans ht htU.le)).2]

end
end ViramelisIV
#print axioms ViramelisIV.bounded_forward_repulsion_zero
