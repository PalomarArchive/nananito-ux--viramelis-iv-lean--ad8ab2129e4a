module
public import ShootingOpenOutcomes
public import ShootingUnique

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem oriented_open_outcomes_no_reverse (escape ret conn : Set ℝ) (L R a b : ℝ)
    (he : IsOpen escape) (hr : IsOpen ret) (hed : Disjoint escape ret)
    (htri : Ioo L R ⊆ escape ∪ ret ∪ conn)
    (hor : ∀ k∈Ioo L R, k∈conn → ∃ δ>0,∀ q∈Ioo (k-δ) k, q∈Ioo L R → q∈escape)
    (ha : a∈Ioo L R) (hb : b∈Ioo L R) (hab : a<b)
    (har : a∈ret) (hbe : b∈escape) : False := by
  let S:= Icc a b ∩ escape
  have hSne : S.Nonempty := ⟨b,⟨hab.le,le_rfl⟩,hbe⟩
  have hSbd : BddBelow S := ⟨a,fun z hz=>hz.1.1⟩
  let k:=sInf S
  have hkB : k≤b := csInf_le hSbd ⟨⟨hab.le,le_rfl⟩,hbe⟩
  have hkA : a≤k := le_csInf hSne fun z hz=>hz.1.1
  obtain ⟨δ,hδ,hδB⟩ := Metric.isOpen_iff.mp hr a har
  let d:=min (δ/2) ((b-a)/2)
  have hd : 0<d := lt_min (by positivity) (by linarith)
  have hkA' : a+d≤k := by
    apply le_csInf hSne
    intro z hz
    by_contra hn
    have hzδ : dist z a<δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1.1)]
      have hh := min_le_left (δ/2) ((b-a)/2)
      linarith
    have hzR := hδB hzδ
    exact Set.disjoint_left.mp hed hz.2 hzR
  have hkI : k∈Ioo L R := ⟨lt_of_lt_of_le ha.1 hkA,lt_of_le_of_lt hkB hb.2⟩
  have hkE : k∉escape := by
    intro hke
    obtain ⟨e,he0,heB⟩ := Metric.isOpen_iff.mp he k hke
    let j:=k-min (e/2) ((k-a)/2)
    have hmin : 0<min (e/2) ((k-a)/2) := lt_min (by positivity) (by linarith)
    have hjk : j<k := by unfold j; linarith
    have hja : a≤j := by unfold j; linarith [min_le_right (e/2) ((k-a)/2)]
    have hjE : j∈escape := heB (by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hjk.le)]
      unfold j
      linarith [min_le_left (e/2) ((k-a)/2)])
    have hh := csInf_le hSbd (show j∈S from ⟨⟨hja,le_trans hjk.le hkB⟩,hjE⟩)
    exact (not_le_of_gt hjk) hh
  have hkR : k∉ret := by
    intro hkr
    obtain ⟨e,he0,heB⟩ := Metric.isOpen_iff.mp hr k hkr
    obtain ⟨z,hz,hzk⟩ := exists_lt_of_csInf_lt hSne (show k<k+e by linarith)
    have hzk' : k≤z := csInf_le hSbd hz
    have hzR : z∈ret := heB (by rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hzk')]; linarith)
    exact Set.disjoint_left.mp hed hz.2 hzR
  have hkC : k∈conn := by
    rcases htri hkI with h|h
    · rcases h with h|h
      · exact False.elim (hkE h)
      · exact False.elim (hkR h)
    · exact h
  obtain ⟨e,he0,heB⟩ := hor k hkI hkC
  let j:=k-min (e/2) ((k-a)/2)
  have hmin : 0<min (e/2) ((k-a)/2) := lt_min (by positivity) (by linarith)
  have hjk : j<k := by unfold j; linarith
  have hja : a≤j := by unfold j; linarith [min_le_right (e/2) ((k-a)/2)]
  have hjI : j∈Ioo L R := ⟨lt_of_lt_of_le ha.1 hja,lt_trans hjk hkI.2⟩
  have hjE : j∈escape := heB j ⟨by unfold j; linarith [min_le_left (e/2) ((k-a)/2)],hjk⟩ hjI
  have hh := csInf_le hSbd (show j∈S from ⟨⟨hja,le_trans hjk.le hkB⟩,hjE⟩)
  exact (not_le_of_gt hjk) hh

theorem oriented_open_outcomes_unique (escape ret conn : Set ℝ) (L R : ℝ)
    (he : IsOpen escape) (hr : IsOpen ret) (hed : Disjoint escape ret)
    (htri : Ioo L R ⊆ escape ∪ ret ∪ conn)
    (hor : ∀ k∈Ioo L R, k∈conn → ∃ δ>0,
      (∀ q∈Ioo (k-δ) k, q∈Ioo L R → q∈escape) ∧
      (∀ q∈Ioo k (k+δ), q∈Ioo L R → q∈ret)) :
    ∀ a∈Ioo L R,∀ b∈Ioo L R,a∈conn → b∈conn → a=b := by
  have hn : ∀ a∈Ioo L R,∀ b∈Ioo L R,a∈conn → b∈conn → a<b → False := by
    intro a ha b hb haC hbC hab
    obtain ⟨da,hda,_,hra⟩ := hor a ha haC
    obtain ⟨db,hdb,heb,_⟩ := hor b hb hbC
    let d:=min (min (da/2) (db/2)) ((b-a)/4)
    have hd : 0<d := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
    let u:=a+d
    let v:=b-d
    have huv : u<v := by unfold u v d; linarith [min_le_right (min (da/2) (db/2)) ((b-a)/4)]
    have huI : u∈Ioo L R := ⟨by unfold u; linarith [ha.1],by unfold u d; linarith [hb.2,min_le_right (min (da/2) (db/2)) ((b-a)/4)]⟩
    have hvI : v∈Ioo L R := ⟨by linarith [huI.1,huv],by unfold v; linarith [hb.2]⟩
    have huR : u∈ret := hra u ⟨by unfold u; linarith,by unfold u d; linarith [le_trans (min_le_left (min (da/2) (db/2)) ((b-a)/4)) (min_le_left (da/2) (db/2))]⟩ huI
    have hvE : v∈escape := heb v ⟨by unfold v d; linarith [le_trans (min_le_left (min (da/2) (db/2)) ((b-a)/4)) (min_le_right (da/2) (db/2))],by unfold v; linarith⟩ hvI
    exact oriented_open_outcomes_no_reverse escape ret conn L R u v he hr hed htri
      (fun k hk hc=>by obtain ⟨δ,hδ,hl,_⟩:=hor k hk hc; exact ⟨δ,hδ,hl⟩) huI hvI huv huR hvE
  intro a ha b hb haC hbC
  exact le_antisymm (le_of_not_gt (fun h=>hn b hb a ha hbC haC h)) (le_of_not_gt (fun h=>hn a ha b hb haC hbC h))

end
end ViramelisIV
#print axioms ViramelisIV.oriented_open_outcomes_no_reverse
#print axioms ViramelisIV.oriented_open_outcomes_unique
