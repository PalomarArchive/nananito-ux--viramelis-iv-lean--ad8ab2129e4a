module
public import ShootingOrientedCrossing
public import OrientedOutcomePartition
public import ShootingCommonUnique

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_common_family_outcome_partition
    (Z : ℝ→ℝ→ℝ×ℝ) (A N a b l H c η hi : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A ∧ A<a) (ha : 0<a ∧ a<l) (hl : l<N ∧ N<b)
    (hab : 2*b=1+a) (hη : 0<η) (hf : activeF b H c l=0)
    (hhi : hi∈Ioo (shootingDl a l) (shootingK0 b)) (hnHi : shootingN a hi<N)
    (hZ : ∀ j,Z j 0=(shootingF b j a,a) ∧
        ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t) :
    ∀ k∈Ioo (shootingDl a l) hi,
      (shootingConnection Z a k ∧ ∀ t>0,(Z k t).2∈Ioo a (shootingN a k)) →
      (∀ j∈Ioo (shootingDl a l) k,j∈robustEscape (fun q t=>(Z q t).2) (shootingN a) a) ∧
      (∀ j∈Ioo k hi,j∈robustReturn (fun q t=>(Z q t).2) (shootingN a) a) := by
  let lo:=shootingDl a l
  let p:=clampReal lo hi
  let M:=fun k t=>(Z (p k) t).2
  let n:=fun k=>shootingN a (p k)
  let E:=robustEscape M n a
  let R:=robustReturn M n a
  let C:={k|shootingConnection Z a k ∧ ∀ t>0,(Z k t).2∈Ioo a (shootingN a k)}
  obtain ⟨he,hr⟩ := shooting_closed_parameter_family_open Z A N a b l H c η hi hb hA ha hl hab hη hf hhi hZ
  have hp (k : ℝ) (hk : k∈Ioo lo hi) : p k=k := clampReal_eq lo hi k (Ioo_subset_Icc_self hk)
  have heq (k : ℝ) (hk : k∈Ioo lo hi) :
    k∈E ↔ k∈robustEscape (fun q t=>(Z q t).2) (shootingN a) a := by
    change (∃ T>0,shootingN a (p k)<(Z (p k) T).2 ∧ ∀ t∈Ioc 0 T,a<(Z (p k) t).2) ↔ _
    rw [hp k hk]
    rfl
  have hrq (k : ℝ) (hk : k∈Ioo lo hi) :
    k∈R ↔ k∈robustReturn (fun q t=>(Z q t).2) (shootingN a) a := by
    change (∃ T>0,(Z (p k) T).2<a ∧ ∀ t∈Icc 0 T,(Z (p k) t).2<shootingN a (p k)) ↔ _
    rw [hp k hk]
    rfl
  have htri : Ioo lo hi ⊆ E ∪ R ∪ C := by
    intro k hk
    rcases shooting_family_trichotomy Z A N a b l H c η hi k hb hA ha hl hab hη hf hhi hnHi hk hZ with h|h|h
    · exact Or.inl (Or.inl ((heq k hk).mpr h))
    · exact Or.inl (Or.inr ((hrq k hk).mpr h))
    · exact Or.inr h
  have hor : ∀ k∈Ioo lo hi,k∈C → ∃ δ>0,
      (∀ j∈Ioo (k-δ) k,j∈Ioo lo hi → j∈E) ∧
      (∀ j∈Ioo k (k+δ),j∈Ioo lo hi → j∈R) := by
    intro k hk hc
    obtain ⟨δ,hδ,hleft,hright⟩ := shooting_connection_oriented_crossing Z A N a b l H c η hi k hb hA ha hl hab hη hf hhi hnHi hk hZ hc.1 hc.2
    exact ⟨δ,hδ,fun j hj hj' => (heq j hj').mpr (hleft j hj hj'),fun j hj hj'=>(hrq j hj').mpr (hright j hj hj')⟩
  intro k hk hkC
  obtain ⟨hl',hr'⟩ := oriented_open_outcomes_partition E R C lo hi k he hr (robust_return_escape_disjoint M n a).symm htri hor hk hkC
  exact ⟨fun j hj=>(heq j ⟨hj.1,lt_trans hj.2 hk.2⟩).mp (hl' j hj),fun j hj=>(hrq j ⟨lt_trans hk.1 hj.1,hj.2⟩).mp (hr' j hj)⟩

end
end ViramelisIV
#print axioms ViramelisIV.shooting_common_family_outcome_partition
