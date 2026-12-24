module
public import JointAncientEquilibriumFamily

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ancient_strict_inside (F : ℝ→ℝ→ℝ) (Y : ℝ→ℝ) (a b : ℝ)
    (hY : ∀ t<0,Y t∈Icc a b)
    (hder : ∀ t<0,HasDerivAt Y (F t (Y t)) t)
    (hwall : ∀ t<0,0<F t a ∧ F t b<0) :
    ∀ t<0,Y t∈Ioo a b := by
  intro t ht
  have hh := hY t ht
  refine ⟨lt_of_le_of_ne hh.1 ?_,lt_of_le_of_ne hh.2 ?_⟩
  · intro he
    have hmin : IsLocalMin Y t := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      rw [←he]
      exact (hY u hu).1
    have hzero := hmin.hasDerivAt_eq_zero (hder t ht)
    rw [←he] at hzero
    linarith [(hwall t ht).1]
  · intro he
    have hmax : IsLocalMax Y t := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      rw [he]
      exact (hY u hu).2
    have hzero := hmax.hasDerivAt_eq_zero (hder t ht)
    rw [he] at hzero
    linarith [(hwall t ht).2]

theorem ancient_uniform_interior_margin (Y : ℝ→ℝ) (Z a b T : ℝ) (hT : T<0)
    (hZ : Z∈Ioo a b)
    (hY : ∀ t<0,Y t∈Ioo a b)
    (hC : ∀ t<0,ContinuousAt Y t)
    (hlim : Tendsto Y atBot (𝓝 Z)) :
    ∃ δ>0,(Z∈Icc (a+δ) (b-δ)) ∧ ∀ t≤T,Y t∈Icc (a+δ) (b-δ) := by
  let d:=min (Z-a) (b-Z)/4
  have hd : 0<d := div_pos (lt_min (sub_pos.mpr hZ.1) (sub_pos.mpr hZ.2)) (by norm_num)
  have hda : 4*d≤Z-a := by unfold d; linarith [min_le_left (Z-a) (b-Z)]
  have hdb : 4*d≤b-Z := by unfold d; linarith [min_le_right (Z-a) (b-Z)]
  obtain ⟨S,hS⟩:=eventually_atBot.mp (Metric.tendsto_nhds.mp hlim d hd)
  let s:=min S T
  have hs : s≤T := min_le_right _ _
  have hsS : s≤S := min_le_left _ _
  have hC' : ContinuousOn Y (Icc s T) := fun t ht=>(hC t (lt_of_le_of_lt ht.2 hT)).continuousWithinAt
  have hK : IsCompact (Y '' Icc s T) := isCompact_Icc.image_of_continuousOn hC'
  have hne : (Y '' Icc s T).Nonempty := ⟨Y T,⟨T,⟨hs,le_rfl⟩,rfl⟩⟩
  obtain ⟨l,hl,hmin⟩:=hK.exists_isLeast hne
  obtain ⟨r,hr,hmax⟩:=hK.exists_isGreatest hne
  obtain ⟨tl,htl,hel⟩:=hl
  obtain ⟨tr,htr,her⟩:=hr
  have hla : a<l := hel ▸ (hY tl (lt_of_le_of_lt htl.2 hT)).1
  have hrb : r<b := her ▸ (hY tr (lt_of_le_of_lt htr.2 hT)).2
  let δ:=min d (min (l-a) (b-r))/2
  have hδ : 0<δ := div_pos (lt_min hd (lt_min (sub_pos.mpr hla) (sub_pos.mpr hrb))) (by norm_num)
  have hδd : δ≤d := by unfold δ; linarith [min_le_left d (min (l-a) (b-r))]
  have hδl : δ≤l-a := by unfold δ; linarith [min_le_right d (min (l-a) (b-r)),min_le_left (l-a) (b-r)]
  have hδr : δ≤b-r := by unfold δ; linarith [min_le_right d (min (l-a) (b-r)),min_le_right (l-a) (b-r)]
  refine ⟨δ,hδ,⟨by linarith,by linarith⟩,?_⟩
  intro t ht
  by_cases h : t≤s
  · have hh:=hS t (le_trans h hsS)
    rw [Real.dist_eq] at hh
    have ha:=abs_lt.mp hh
    exact ⟨by linarith,by linarith⟩
  · have hmem : Y t∈Y '' Icc s T := ⟨t,⟨le_of_not_ge h,ht⟩,rfl⟩
    exact ⟨by linarith [hmin hmem],by linarith [hmax hmem]⟩

end
end ViramelisIV
#print axioms ViramelisIV.ancient_strict_inside
#print axioms ViramelisIV.ancient_uniform_interior_margin
