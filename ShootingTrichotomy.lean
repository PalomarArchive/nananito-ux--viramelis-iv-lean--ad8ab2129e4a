module
public import ShootingExit
public import ShootingTrappedConnection

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_local_return_strict (x m : ℝ→ℝ) (s t a b l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hk : k<1/(2*b)) (ha : 0<a ∧ a<l) (hl : l<b)
    (hf : activeF b H c l=0)
    (hstate : ∀ u∈Icc s t,(0<x u ∧ x u<1) ∧ (0<m u ∧ m u<b))
    (hxd : ∀ u∈Icc s t,HasDerivAt x (X (x u)*shootingG b H c η (m u)) u)
    (hmd : ∀ u∈Icc s t,HasDerivAt m (shootingW b k x m u) u)
    (hstart : m s=a ∧ x s=shootingF b k a)
    (hst : s<t) (hmt : m t=a) (hm : ∀ u∈Ioo s t,a<m u) :
    shootingW b k x m t<0 ∧ shootingF b k a<x t := by
  let V:=fun u=>activeEnergy b l (shootingF b k l) η (x u) (m u)
  let V':=fun u=>(shootingF b k (m u)-shootingF b k l)*shootingG b H c η (m u)
  have hl' : 0<l ∧ l<b := ⟨lt_trans ha.1 ha.2,hl⟩
  have hV : ∀ u∈Icc s t,HasDerivAt V (V' u) u := fun u hu=>
    shooting_energy_derivative_rescaled x m u b H c k η l hb hη hf (hstate u hu).1 (hstate u hu).2 (hxd u hu) (hmd u hu)
  have hVp : 0<V' s := shooting_energy_increasing b H c k η (x s) (m s) l hb.1.ne'
    (hstate s ⟨le_rfl,hst.le⟩).2 hl' hη (lt_trans (hstate s ⟨le_rfl,hst.le⟩).2.2 hb.2) hk hf (by rw [hstart.1]; exact ha.2.ne)
  obtain ⟨u,hu,hu'⟩ := positive_derivative_right_of_zero (fun z=>V z-V s) s t (V' s) hst hVp
    ((hV s ⟨le_rfl,hst.le⟩).sub_const (V s)) (by simp)
  have hmono : V u≤V t := by
    apply neg_le_neg_iff.mp
    apply derivative_nonpositive_endpoint (fun z=>-V z) (fun z=>-V' z) u t hu.2
    · exact fun z hz=>(hV z ⟨le_trans hu.1.le hz.1,hz.2⟩).neg.continuousAt.continuousWithinAt
    · exact fun z hz=>(hV z ⟨le_trans hu.1.le hz.1.le,hz.2.le⟩).neg
    · intro z hz
      have hzs : z∈Icc s t := ⟨le_trans hu.1.le hz.1.le,hz.2.le⟩
      by_cases he : m z=l
      · simp [V',he]
      · have hh := (hstate z hzs).2
        exact neg_nonpos.mpr (shooting_energy_increasing b H c k η (x z) (m z) l hb.1.ne' hh hl' hη (lt_trans hh.2 hb.2) hk hf he).le
  have hVstrict : V s<V t := by linarith
  have hle := first_wall_return_incoming m s t a _ hst hmt hm (hmd t ⟨hst.le,le_rfl⟩)
  have hne : shootingW b k x m t≠0 := by
    intro he
    have he' : x t=shootingF b k a := by unfold shootingW at he; rw [hmt] at he; linarith
    unfold V at hVstrict
    rw [hmt,he',hstart.1,hstart.2] at hVstrict
    exact (lt_irrefl _ hVstrict)
  have hlt : shootingW b k x m t<0 := lt_of_le_of_ne hle hne
  refine ⟨hlt,?_⟩
  unfold shootingW at hlt
  rw [hmt] at hlt
  linarith

theorem shooting_first_boundary_contact (m : ℝ→ℝ) (s u a n : ℝ)
    (hcn : Continuous m) (hsu : s<u) (hinside : ∀ t∈Ioc s u,m t∈Ioo a n)
    (hexit : ∃ t≥u,m t≤a ∨ n≤m t) :
    ∃ t>u,(m t=a ∨ m t=n) ∧ ∀ z∈Ioo s t,m z∈Ioo a n := by
  obtain ⟨v,hv,hvexit⟩ := hexit
  have hu := hinside u ⟨hsu,le_rfl⟩
  have hbound : ∃ z∈Icc u v,m z=a ∨ m z=n := by
    rcases hvexit with h|h
    · obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' hv hcn.continuousOn (show a∈Icc (m v) (m u) from ⟨h,hu.1.le⟩)
      exact ⟨z,hz,Or.inl hz'⟩
    · obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hv hcn.continuousOn (show n∈Icc (m u) (m v) from ⟨hu.2.le,h⟩)
      exact ⟨z,hz,Or.inr hz'⟩
  let S:= Icc u v ∩ m ⁻¹' ({a,n}:Set ℝ)
  have hclosedPair : IsClosed ({a,n}:Set ℝ) := Set.Finite.isClosed (by simp)
  have hcS : IsCompact S := isCompact_Icc.inter_right (hclosedPair.preimage hcn)
  obtain ⟨z,hz,hz'⟩ := hbound
  have hzS : z∈S := ⟨hz,by simpa only [mem_preimage,mem_insert_iff,mem_singleton_iff] using hz'⟩
  obtain ⟨t,ht⟩ := hcS.exists_isLeast ⟨z,hzS⟩
  have htu : u<t := by
    apply lt_of_le_of_ne ht.1.1.1
    intro he
    have hh := ht.1.2
    change m t∈({a,n}:Set ℝ) at hh
    rw [← he] at hh
    simp only [mem_insert_iff,mem_singleton_iff] at hh
    rcases hh with h|h <;> linarith [hu.1,hu.2]
  have hmt : m t=a ∨ m t=n := by simpa only [mem_preimage,mem_insert_iff,mem_singleton_iff] using ht.1.2
  refine ⟨t,htu,hmt,?_⟩
  intro w hw
  by_cases huw : w≤u
  · exact hinside w ⟨hw.1,huw⟩
  · have huw' : u<w := lt_of_not_ge huw
    have hbad : ¬ (m w≤a ∨ n≤m w) := by
      intro hh
      have hz' : ∃ z∈Icc u w,m z=a ∨ m z=n := by
        rcases hh with h|h
        · obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' huw'.le hcn.continuousOn (show a∈Icc (m w) (m u) from ⟨h,hu.1.le⟩)
          exact ⟨z,hz,Or.inl hz'⟩
        · obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc huw'.le hcn.continuousOn (show n∈Icc (m u) (m w) from ⟨hu.2.le,h⟩)
          exact ⟨z,hz,Or.inr hz'⟩
      obtain ⟨z,hz,hz'⟩ := hz'
      have hzS : z∈S := ⟨⟨hz.1,le_trans hz.2 (le_trans hw.2.le ht.1.1.2)⟩,
        by simpa only [mem_preimage,mem_insert_iff,mem_singleton_iff] using hz'⟩
      linarith [ht.2 hzS,hz.2,hw.2]
    exact ⟨lt_of_not_ge (fun h=>hbad (Or.inl h)),lt_of_not_ge (fun h=>hbad (Or.inr h))⟩

theorem shooting_three_outcomes_on_extended_path (x m : ℝ→ℝ) (s a b l n H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b)
    (hη : 0<η) (hk : k<1/(2*b)) (hf : activeF b H c l=0) (hFn : shootingF b k n=1)
    (_hcx : Continuous x) (hcm : Continuous m)
    (hstate : ∀ t≥s,m t∈Icc a n → 0<x t ∧ x t<1)
    (hstart : m s=a ∧ x s=shootingF b k a)
    (hxd : ∀ t≥s,m t∈Icc a n → HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥s,m t∈Icc a n → HasDerivAt m (shootingW b k x m t) t)
    (hdepart : ∃ u>s,∀ t∈Ioc s u,m t∈Ioo a n) :
    (∃ t>s,m t=n ∧ 0<shootingW b k x m t ∧ ∀ z∈Ioo s t,m z∈Ioo a n) ∨
    (∃ t>s,m t=a ∧ shootingW b k x m t<0 ∧ shootingF b k a<x t ∧ ∀ z∈Ioo s t,m z∈Ioo a n) ∨
    (Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 n)) := by
  obtain ⟨u,hu,hinside⟩ := hdepart
  by_cases hex : ∃ t≥u,m t≤a ∨ n≤m t
  · obtain ⟨t,ht,hm,hmBefore⟩ := shooting_first_boundary_contact m s u a n hcm hu hinside hex
    have hst := lt_trans hu ht
    have han := lt_trans ha.2 hl.1
    have hclosed : ∀ z∈Icc s t,m z∈Icc a n := by
      intro z hz
      rcases eq_or_lt_of_le hz.1 with h|h
      · rw [← h,hstart.1]; exact ⟨le_rfl,han.le⟩
      · rcases eq_or_lt_of_le hz.2 with he|he
        · rw [he]; rcases hm with hm|hm
          · rw [hm]; exact ⟨le_rfl,han.le⟩
          · rw [hm]; exact ⟨han.le,le_rfl⟩
        · exact Ioo_subset_Icc_self (hmBefore z ⟨h,he⟩)
    rcases hm with hma|hmn
    · right; left
      have hh := shooting_local_return_strict x m s t a b l H c k η hb hη hk ha (lt_trans hl.1 hl.2) hf
        (fun z hz=>⟨hstate z hz.1 (hclosed z hz),lt_of_lt_of_le ha.1 (hclosed z hz).1,lt_of_le_of_lt (hclosed z hz).2 hl.2⟩)
        (fun z hz=>hxd z hz.1 (hclosed z hz)) (fun z hz=>hmd z hz.1 (hclosed z hz)) hstart hst hma
        (fun z hz=>(hmBefore z hz).1)
      exact ⟨t,hst,hma,hh.1,hh.2,hmBefore⟩
    · left
      have hxt := (hstate t hst.le (hclosed t ⟨hst.le,le_rfl⟩)).2
      exact ⟨t,hst,hmn,by unfold shootingW; rw [hmn,hFn]; linarith,hmBefore⟩
  · right; right
    push Not at hex
    have hclosed : ∀ t≥s,m t∈Icc a n := by
      intro t ht
      rcases eq_or_lt_of_le ht with h|h
      · rw [← h,hstart.1]; exact ⟨le_rfl,(lt_trans ha.2 hl.1).le⟩
      · by_cases ht' : t≤u
        · exact Ioo_subset_Icc_self (hinside t ⟨h,ht'⟩)
        · exact ⟨(hex t (le_of_not_ge ht')).1.le,(hex t (le_of_not_ge ht')).2.le⟩
    exact shooting_confined_connection x m s a b l n H c k η hb ha hl hη hk hf hFn
      (fun t ht=>⟨hstate t ht (hclosed t ht),hclosed t ht⟩) hstart
      (fun t ht=>hxd t ht (hclosed t ht)) (fun t ht=>hmd t ht (hclosed t ht))

end
end ViramelisIV
#print axioms ViramelisIV.shooting_local_return_strict
#print axioms ViramelisIV.shooting_first_boundary_contact
#print axioms ViramelisIV.shooting_three_outcomes_on_extended_path
