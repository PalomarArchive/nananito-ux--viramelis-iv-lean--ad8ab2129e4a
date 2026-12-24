module
public import ShootingConnectionExistence

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_connection_two_branches (x m : ℝ→ℝ) (a b l n H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b) (hη : 0<η) (hf : activeF b H c l=0)
    (hcx : Continuous x) (hcm : Continuous m)
    (hstart : m 0=a) (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a n)
    (hxd : ∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (shootingW b k x m t) t)
    (hw : ∀ t>0,0<shootingW b k x m t)
    (hxlim : Tendsto x atTop (𝓝 1)) (hmlim : Tendsto m atTop (𝓝 n)) :
    ∃ T R, 0<T ∧ T<R ∧ m T=l ∧ x R=x 0 ∧
      StrictMonoOn m (Ici 0) ∧ StrictAntiOn x (Icc 0 T) ∧ StrictMonoOn x (Ici T) := by
  have hmmono : StrictMonoOn m (Ici 0) := by
    intro s hs t ht hst
    exact derivative_positive_endpoint m (shootingW b k x m) s t hst hcm.continuousOn
      (fun z hz=>hmd z (le_trans hs hz.1.le)) (fun z hz=>hw z (lt_of_le_of_lt hs hz.1))
  have he : ∀ᶠ t in atTop,l<m t := hmlim (Ioi_mem_nhds hl.1)
  obtain ⟨U,hU,hUl⟩ := (he.and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨T,hT,hTl⟩ := intermediate_value_Icc hUl.le hcm.continuousOn
    (show l∈Icc (m 0) (m U) from ⟨by rw [hstart]; exact ha.2.le,hU.le⟩)
  have hT0 : 0<T := lt_of_le_of_ne hT.1 (by intro h; rw [←h,hstart] at hTl; exact ha.2.ne hTl)
  have hl' : 0<l ∧ l<b := ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩
  have hanti : StrictAntiOn x (Icc 0 T) := by
    intro s hs t ht hst
    apply derivative_negative_endpoint x (fun z=>X (x z)*shootingG b H c η (m z)) s t hst hcx.continuousOn
      (fun z hz=>hxd z (le_trans hs.1 hz.1.le))
    intro z hz
    have hz0 : 0≤z := le_trans hs.1 hz.1.le
    have hm := (hstate z hz0).2
    have hml : m z<l := by rw [←hTl]; exact hmmono hz0 hT0.le (lt_of_lt_of_le hz.2 ht.2)
    have hx := (hstate z hz0).1
    exact mul_neg_of_pos_of_neg (mul_pos hx.1 (sub_pos.mpr hx.2))
      ((shooting_g_sign b H c η (m z) l hb hη ⟨lt_of_lt_of_le ha.1 hm.1,lt_of_le_of_lt hm.2 hl.2⟩ hl' hf).1.mpr hml)
  have hmono : StrictMonoOn x (Ici T) := by
    intro s hs t ht hst
    apply derivative_positive_endpoint x (fun z=>X (x z)*shootingG b H c η (m z)) s t hst hcx.continuousOn
      (fun z hz=>hxd z (le_trans hT0.le (le_trans hs hz.1.le)))
    intro z hz
    have hz0 : 0≤z := le_trans hT0.le (le_trans hs hz.1.le)
    have hm := (hstate z hz0).2
    have hml : l<m z := by rw [←hTl]; exact hmmono hT0.le hz0 (lt_of_le_of_lt hs hz.1)
    have hx := (hstate z hz0).1
    exact mul_pos (mul_pos hx.1 (sub_pos.mpr hx.2))
      ((shooting_g_sign b H c η (m z) l hb hη ⟨lt_of_lt_of_le ha.1 hm.1,lt_of_le_of_lt hm.2 hl.2⟩ hl' hf).2.1.mpr hml)
  have hmin : x T<x 0 := hanti ⟨le_rfl,hT0.le⟩ ⟨hT0.le,le_rfl⟩ hT0
  have he' : ∀ᶠ t in atTop,x 0<x t := hxlim (Ioi_mem_nhds (hstate 0 le_rfl).1.2)
  obtain ⟨V,hV,hTV⟩ := (he'.and (eventually_gt_atTop T)).exists
  obtain ⟨R,hR,hRx⟩ := intermediate_value_Icc hTV.le hcx.continuousOn (show x 0∈Icc (x T) (x V) from ⟨hmin.le,hV.le⟩)
  have hTR : T<R := lt_of_le_of_ne hR.1 (by intro he; rw [←he] at hRx; exact hmin.ne hRx)
  exact ⟨T,R,hT0,hTR,hTl,hRx,hmmono,hanti,hmono⟩

end
end ViramelisIV
#print axioms ViramelisIV.shooting_connection_two_branches
