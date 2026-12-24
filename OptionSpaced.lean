module
public import OptionSharp
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section


open Set
open scoped BigOperators
namespace ViramelisIV
noncomputable section

def spacedCenter (n : ℕ) (i : Fin n) : ℝ := 1/2+((i.val:ℝ)+1)/(2*((n:ℝ)+1))
def spacedRadius (n : ℕ) : ℝ := 1/(8*((n:ℝ)+1))

theorem spaced_radius_pos (n : ℕ) : 0<spacedRadius n := by unfold spacedRadius; positivity

theorem spaced_center_bounds (n : ℕ) (i : Fin n) :
    1/2+spacedRadius n<spacedCenter n i ∧ spacedCenter n i+spacedRadius n<1 := by
  have hn : 0<(n:ℝ)+1 := by positivity
  have hi : (i.val:ℝ)+1≤(n:ℝ) := by exact_mod_cast i.isLt
  have hi0 : 0≤(i.val:ℝ) := by positivity
  unfold spacedRadius spacedCenter
  constructor
  · have hh : 1/(8*((n:ℝ)+1))<((i.val:ℝ)+1)/(2*((n:ℝ)+1)) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg hi0 hn.le]
    linarith
  · have hh : ((i.val:ℝ)+1)/(2*((n:ℝ)+1))+1/(8*((n:ℝ)+1))<1/2 := by
      rw [show ((i.val:ℝ)+1)/(2*((n:ℝ)+1))+1/(8*((n:ℝ)+1)) =
        (4*((i.val:ℝ)+1)+1)/(8*((n:ℝ)+1)) by field_simp [hn.ne']; ring]
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith

theorem spaced_center_separated (n : ℕ) (i j : Fin n) (hij : i≠j) :
    2*spacedRadius n≤|spacedCenter n i-spacedCenter n j| := by
  have hn : 0<(n:ℝ)+1 := by positivity
  have hne : i.val≠j.val := fun h=>hij (Fin.ext h)
  have he : spacedCenter n i-spacedCenter n j=((i.val:ℝ)-(j.val:ℝ))/(2*((n:ℝ)+1)) := by
    unfold spacedCenter
    ring
  rw [he,abs_div,abs_of_pos (show 0<2*((n:ℝ)+1) by positivity)]
  have hgap : 1≤|(i.val:ℝ)-(j.val:ℝ)| := by
    rcases lt_or_gt_of_ne hne with h|h
    · have h' : (i.val:ℝ)+1≤(j.val:ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (j.val:ℝ)+1≤(i.val:ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  unfold spacedRadius
  rw [le_div_iff₀ (show 0<2*((n:ℝ)+1) by positivity)]
  have hh : 2*(1/(8*((n:ℝ)+1)))*(2*((n:ℝ)+1))=1/2 := by field_simp [hn.ne']; norm_num
  linarith

theorem spaced_cost_valid (n : ℕ) (i : Fin n) :
    let a := 2*spacedCenter n i-1
    let c := (1-a)^2/8-(spacedRadius n)^2/2
    0<a ∧ a<1 ∧ 0<c := by
  dsimp
  have hh := spaced_center_bounds n i
  have hd := spaced_radius_pos n
  exact ⟨by linarith [hh.1],by linarith [hh.2],by
    nlinarith [mul_pos (show 0<1-spacedCenter n i-spacedRadius n by linarith [hh.2])
      (show 0<1-spacedCenter n i+spacedRadius n by linarith [hh.2])]⟩

theorem option_superlevel_half_radius (b d w m : ℝ) (hd : 0<d) (hw : 0<w) :
    3*w*d^2/8 < w*optionValue b (d^2/2) m ↔ m∈Ioo (b-d/2) (b+d/2) := by
  have hconst : 0<3*w*d^2/8 := by positivity
  unfold optionValue
  rw [mul_max_of_nonneg _ _ hw.le, mul_zero,lt_max_iff]
  constructor
  · rintro (h|h)
    · linarith
    · have hsq : (m-b)^2<(d/2)^2 := by
        have h' : w*((d/2)^2-(m-b)^2)>0 := by nlinarith
        exact sub_pos.mp ((mul_pos_iff.mp h').resolve_right (by intro h; linarith [h.1])).2
      constructor
      · by_contra hn
        push Not at hn
        nlinarith [mul_nonneg (show 0≤-(m-b)-d/2 by linarith) (show 0≤-(m-b)+d/2 by linarith)]
      · by_contra hn
        push Not at hn
        nlinarith [mul_nonneg (show 0≤m-b-d/2 by linarith) (show 0≤m-b+d/2 by linarith)]
  · intro hm
    right
    have hh := mul_pos (show 0<d/2-(m-b) by linarith [hm.2]) (show 0<d/2+(m-b) by linarith [hm.1])
    have hh' := mul_pos hw hh
    nlinarith

theorem spaced_option_superlevel (n : ℕ) (hn : 0<n) :
    let b:=spacedCenter n
    let d:=spacedRadius n
    let w:ℝ:=1/(n:ℝ)
    let κ:=3*w*d^2/8
    0<κ ∧ probabilityVector (fun _ : Fin n=>w) ∧
    {m | κ<finiteOptionValue (fun _ : Fin n=>w) b (fun _=>d^2/2) m} =
      ⋃ i : Fin n,Ioo (b i-d/2) (b i+d/2) := by
  dsimp
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hw : 0<1/(n:ℝ) := div_pos (by norm_num) hn'
  have hd := spaced_radius_pos n
  refine ⟨by positivity,⟨fun _=>hw.le,?_⟩,?_⟩
  · simp [hn'.ne']
  · ext m
    rw [mem_ofPred_eq,mem_iUnion,option_mixture_superlevel _ _ _ _ hd (by positivity) _ hw
      (fun i j h=>spaced_center_separated n i j h)]
    exact exists_congr (fun i=>option_superlevel_half_radius (spacedCenter n i) (spacedRadius n) (1/(n:ℝ)) m hd hw)

end
end ViramelisIV
#print axioms ViramelisIV.spaced_radius_pos
#print axioms ViramelisIV.spaced_center_bounds
#print axioms ViramelisIV.spaced_center_separated
#print axioms ViramelisIV.spaced_cost_valid
#print axioms ViramelisIV.option_superlevel_half_radius
#print axioms ViramelisIV.spaced_option_superlevel
