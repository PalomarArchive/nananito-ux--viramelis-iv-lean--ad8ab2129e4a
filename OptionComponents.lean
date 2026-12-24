module
public import OptionSpaced

@[expose] public section


open Set
open scoped BigOperators
namespace ViramelisIV
noncomputable section

def disjointPeakIntervals {I : Type*} (b : I→ℝ) (d : ℝ) : Set ℝ :=
  ⋃ i, Ioo (b i-d/2) (b i+d/2)

theorem separated_peak_gap {I : Type*} (b : I→ℝ) (d : ℝ) (hd : 0<d)
    (hsep : ∀ i j, i≠j → 2*d≤|b i-b j|) (i : I) (z : ℝ)
    (hz : |z-b i|=d) : z∉disjointPeakIntervals b d := by
  intro hn
  obtain ⟨j,hj⟩ := mem_iUnion.mp hn
  have hj' : |z-b j|<d/2 := abs_lt.mpr ⟨by linarith [hj.1],by linarith [hj.2]⟩
  by_cases he : j=i
  · rw [he,hz] at hj'
    linarith
  · have hh := abs_add_le (b j-z) (z-b i)
    rw [show b j-z+(z-b i)=b j-b i by ring,abs_sub_comm (b j) z,hz] at hh
    linarith [hsep j i he]

theorem separated_peak_component {I : Type*} (b : I→ℝ) (d : ℝ) (hd : 0<d)
    (hsep : ∀ i j, i≠j → 2*d≤|b i-b j|) (i : I) :
    connectedComponentIn (disjointPeakIntervals b d) (b i)=Ioo (b i-d/2) (b i+d/2) := by
  let S:=disjointPeakIntervals b d
  let C:=connectedComponentIn S (b i)
  let A:=Ioo (b i-d/2) (b i+d/2)
  have hbi : b i∈A := ⟨by linarith,by linarith⟩
  have hAS : A⊆S := fun z hz=>mem_iUnion.mpr ⟨i,hz⟩
  have hbiS : b i∈S := hAS hbi
  have hbiC : b i∈C := mem_connectedComponentIn hbiS
  have hCA : C⊆A := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (connectedComponentIn_subset S (b i) hz)
    by_cases he : j=i
    · simpa only [he] using hj
    have hsep' := hsep j i he
    have hc := (isPreconnected_connectedComponentIn : IsPreconnected C).ordConnected
    rcases abs_cases (b j-b i) with h|h
    · have hpos : b i+d<z := by rw [h.1] at hsep'; linarith [hj.1]
      have hmid : b i+d∈C := hc.out hbiC hz ⟨by linarith,hpos.le⟩
      have hh : b i+d∉S := separated_peak_gap b d hd hsep i (b i+d) (by ring_nf; exact abs_of_pos hd)
      exact False.elim (hh (connectedComponentIn_subset S (b i) hmid))
    · have hneg : z<b i-d := by rw [h.1] at hsep'; linarith [hj.2]
      have hmid : b i-d∈C := hc.out hz hbiC ⟨hneg.le,by linarith⟩
      have hh : b i-d∉S := separated_peak_gap b d hd hsep i (b i-d) (by ring_nf; rw [abs_neg,abs_of_pos hd])
      exact False.elim (hh (connectedComponentIn_subset S (b i) hmid))
  exact Set.Subset.antisymm hCA (isPreconnected_Ioo.subset_connectedComponentIn hbi hAS)

theorem separated_peak_components_unique {I : Type*} (b : I→ℝ) (d : ℝ) (hd : 0<d)
    (hsep : ∀ i j, i≠j → 2*d≤|b i-b j|) (z : ℝ) (hz : z∈disjointPeakIntervals b d) :
    ∃! i, connectedComponentIn (disjointPeakIntervals b d) z=Ioo (b i-d/2) (b i+d/2) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  have hC := separated_peak_component b d hd hsep i
  have hzC : z∈connectedComponentIn (disjointPeakIntervals b d) (b i) := by rw [hC]; exact hi
  have hEq := connectedComponentIn_eq hzC
  refine ⟨i,?_ ,?_⟩
  · exact hEq.symm.trans hC
  · intro j hj
    have hz' : z∈Ioo (b j-d/2) (b j+d/2) := by rw [← hj]; exact mem_connectedComponentIn hz
    by_contra hn
    have hsep' := hsep j i hn
    have h1 : |z-b i|<d/2 := abs_lt.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩
    have h2 : |b j-z|<d/2 := by rw [abs_sub_comm]; exact abs_lt.mpr ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
    have h := abs_add_le (b j-z) (z-b i)
    rw [show b j-z+(z-b i)=b j-b i by ring] at h
    linarith

theorem option_arbitrary_component_count (n : ℕ) (hn : 0<n) :
    ∃ (a c w : Fin n→ℝ) (κ : ℝ) (b : Fin n→ℝ) (d : ℝ),
      (∀ i, 0<a i ∧ a i<1 ∧ 0<c i) ∧ probabilityVector w ∧ 0<κ ∧ 0<d ∧
      (∀ i, 1/2<b i-d/2 ∧ b i+d/2<1) ∧
      (∀ i j,i≠j → 2*d≤|b i-b j|) ∧
      let S:={m : ℝ | κ<finiteOptionValue w (fun i=>(1+a i)/2) (fun i=>(1-a i)^2/8-c i) m}
      S=disjointPeakIntervals b d ∧
      (∀ i,connectedComponentIn S (b i)=Ioo (b i-d/2) (b i+d/2)) ∧
      (∀ z∈S,∃! i,connectedComponentIn S z=Ioo (b i-d/2) (b i+d/2)) := by
  let b:=spacedCenter n
  let d:=spacedRadius n
  let w:ℝ:=1/(n:ℝ)
  let a:=fun i=>2*b i-1
  let c:=fun i=>(1-a i)^2/8-d^2/2
  let κ:=3*w*d^2/8
  have hd := spaced_radius_pos n
  obtain ⟨hκ,hw,hS⟩ := spaced_option_superlevel n hn
  have hsep : ∀ i j,i≠j → 2*d≤|b i-b j| := fun i j h=>spaced_center_separated n i j h
  refine ⟨a,c,fun _=>w,κ,b,d,(fun i=>spaced_cost_valid n i),hw,hκ,hd,?_,hsep,?_⟩
  · intro i
    have hh := spaced_center_bounds n i
    change 1/2<b i-d/2 ∧ b i+d/2<1
    change 1/2+d<b i ∧ b i+d<1 at hh
    constructor <;> linarith [hh.1,hh.2]
  · have hb' : (fun i=>(1+a i)/2)=b := by funext i; unfold a; ring
    have hh' : (fun i=>(1-a i)^2/8-c i)=(fun _=>d^2/2) := by funext i; unfold c; ring
    dsimp only
    rw [hb',hh']
    have hS' : {m | κ<finiteOptionValue (fun _=>w) b (fun _=>d^2/2) m}=disjointPeakIntervals b d := hS
    rw [hS']
    exact ⟨rfl,fun i=>separated_peak_component b d hd hsep i,fun z hz=>separated_peak_components_unique b d hd hsep z hz⟩

end
end ViramelisIV
#print axioms ViramelisIV.separated_peak_gap
#print axioms ViramelisIV.separated_peak_component
#print axioms ViramelisIV.separated_peak_components_unique
#print axioms ViramelisIV.option_arbitrary_component_count
