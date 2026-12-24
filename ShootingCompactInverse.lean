module
public import ShootingConnectionBranches
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem compact_interval_inverse (f : ℝ→ℝ) (a b c d : ℝ)
    (_hab : a≤b) (hcd : c≤d) (hc : ContinuousOn f (Icc a b))
    (hmap : MapsTo f (Icc a b) (Icc c d)) (hinj : InjOn f (Icc a b))
    (hsurj : SurjOn f (Icc a b) (Icc c d)) :
    ∃ r : ℝ→ℝ, Continuous r ∧ (∀ z,r z∈Icc a b) ∧
      (∀ t∈Icc a b,r (f t)=t) ∧ ∀ z∈Icc c d,f (r z)=z := by
  let F : Icc a b → Icc c d := fun t=>⟨f t,hmap t.2⟩
  have hF : Function.Bijective F := by
    constructor
    · intro u v h
      exact Subtype.ext (hinj u.2 v.2 (congrArg Subtype.val h))
    · intro z
      obtain ⟨t,ht,ht'⟩ := hsurj z.2
      exact ⟨⟨t,ht⟩,Subtype.ext ht'⟩
  let e:=Equiv.ofBijective F hF
  have hcF : Continuous F := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp hc
  have hce : Continuous e := hcF
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hci : Continuous e.symm := hce.continuous_symm_of_equiv_compact_to_t2
  let C : ℝ→Icc c d := fun z=>⟨clampReal c d z,clampReal_mem c d z hcd⟩
  have hC : Continuous C := (clampReal_lipschitz c d).continuous.subtype_mk _
  let r:=fun z=>(e.symm (C z)).val
  have hr : Continuous r := continuous_subtype_val.comp (hci.comp hC)
  have hCeq (z : ℝ) (hz : z∈Icc c d) : C z=⟨z,hz⟩ := Subtype.ext (clampReal_eq c d z hz)
  refine ⟨r,hr,fun z=>(e.symm (C z)).2,?_,?_⟩
  · intro t ht
    have hh := e.symm_apply_apply (⟨t,ht⟩:Icc a b)
    have h : C (f t)=e ⟨t,ht⟩ := hCeq (f t) (hmap ht)
    unfold r
    rw [h,hh]
  · intro z hz
    have hh := e.apply_symm_apply (C z)
    exact (congrArg Subtype.val hh).trans (clampReal_eq c d z hz)

theorem compact_increasing_inverse (f : ℝ→ℝ) (a b : ℝ)
    (hab : a≤b) (hc : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    ∃ r : ℝ→ℝ, Continuous r ∧ (∀ z,r z∈Icc a b) ∧
      (∀ t∈Icc a b,r (f t)=t) ∧ ∀ z∈Icc (f a) (f b),f (r z)=z := by
  have hm' := hm.monotoneOn
  exact compact_interval_inverse f a b (f a) (f b) hab (hm' ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab) hc
    (fun t ht=>⟨hm' ⟨le_rfl,hab⟩ ht ht.1,hm' ht ⟨hab,le_rfl⟩ ht.2⟩)
    hm.injOn (fun z hz=>intermediate_value_Icc hab hc hz)

theorem compact_decreasing_inverse (f : ℝ→ℝ) (a b : ℝ)
    (hab : a≤b) (hc : ContinuousOn f (Icc a b)) (hm : StrictAntiOn f (Icc a b)) :
    ∃ r : ℝ→ℝ, Continuous r ∧ (∀ z,r z∈Icc a b) ∧
      (∀ t∈Icc a b,r (f t)=t) ∧ ∀ z∈Icc (f b) (f a),f (r z)=z := by
  have hm' := hm.antitoneOn
  exact compact_interval_inverse f a b (f b) (f a) hab (hm' ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab) hc
    (fun t ht=>⟨hm' ht ⟨hab,le_rfl⟩ ht.2,hm' ⟨le_rfl,hab⟩ ht ht.1⟩)
    hm.injOn (fun z hz=>intermediate_value_Icc' hab hc hz)

end
end ViramelisIV
#print axioms ViramelisIV.compact_interval_inverse
#print axioms ViramelisIV.compact_increasing_inverse
#print axioms ViramelisIV.compact_decreasing_inverse
