module
public import ShootingExists

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_lower_endpoint_escape (x m : ℝ→ℝ) (s a b l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b)
    (hη : 0<η) (hk : k<1/(2*b)) (hf : activeF b H c l=0)
    (hFl : shootingF b k l=1)
    (hcm : Continuous m)
    (hstate : ∀ t≥s,m t∈Icc a l → 0<x t ∧ x t<1)
    (hstart : m s=a ∧ x s=shootingF b k a)
    (hxd : ∀ t≥s,m t∈Icc a l → HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥s,m t∈Icc a l → HasDerivAt m (shootingW b k x m t) t)
    (hdepart : ∃ u>s,∀ t∈Ioc s u,m t∈Ioo a l) :
    ∃ t>s,m t=l ∧ 0<shootingW b k x m t ∧ ∀ z∈Ioo s t,m z∈Ioo a l := by
  obtain ⟨u,hu,hinside⟩ := hdepart
  have hl' : 0<l ∧ l<b := ⟨lt_trans ha.1 ha.2,hl⟩
  have hF := shooting_F_strictMono b k hb.1 hk
  have hFa : 0<shootingF b k a := by
    rw [← hstart.2]
    exact (hstate s le_rfl (by rw [hstart.1]; exact ⟨le_rfl,ha.2.le⟩)).1
  have hGnon (z : ℝ) (hz : z∈Icc a l) : shootingG b H c η z≤0 := by
    rcases hz.2.eq_or_lt with he|he
    · exact le_of_eq ((shooting_g_sign b H c η z l hb hη ⟨lt_of_lt_of_le ha.1 hz.1,lt_of_le_of_lt hz.2 hl⟩ hl' hf).2.2.mpr he)
    · exact ((shooting_g_sign b H c η z l hb hη ⟨lt_of_lt_of_le ha.1 hz.1,lt_of_le_of_lt hz.2 hl⟩ hl' hf).1.mpr he).le
  by_cases hex : ∃ t≥u,m t≤a ∨ l≤m t
  · obtain ⟨t,ht,hm,hmBefore⟩ := shooting_first_boundary_contact m s u a l hcm hu hinside hex
    have hst := lt_trans hu ht
    have hclosed : ∀ z∈Icc s t,m z∈Icc a l := by
      intro z hz
      rcases eq_or_lt_of_le hz.1 with h|h
      · rw [← h,hstart.1]; exact ⟨le_rfl,ha.2.le⟩
      · rcases eq_or_lt_of_le hz.2 with he|he
        · rw [he]; rcases hm with hm|hm
          · rw [hm]; exact ⟨le_rfl,ha.2.le⟩
          · rw [hm]; exact ⟨ha.2.le,le_rfl⟩
        · exact Ioo_subset_Icc_self (hmBefore z ⟨h,he⟩)
    rcases hm with hma|hml
    · have hreturn := shooting_local_return_strict x m s t a b l H c k η hb hη hk ha hl hf
        (fun z hz=>⟨hstate z hz.1 (hclosed z hz),lt_of_lt_of_le ha.1 (hclosed z hz).1,lt_of_le_of_lt (hclosed z hz).2 hl⟩)
        (fun z hz=>hxd z hz.1 (hclosed z hz)) (fun z hz=>hmd z hz.1 (hclosed z hz)) hstart hst hma
        (fun z hz=>(hmBefore z hz).1)
      have hxle : x t≤x s := by
        apply derivative_nonpositive_endpoint x (fun z=>X (x z)*shootingG b H c η (m z)) s t hst
        · exact fun z hz=>(hxd z hz.1 (hclosed z hz)).continuousAt.continuousWithinAt
        · exact fun z hz=>hxd z hz.1.le (hclosed z (Ioo_subset_Icc_self hz))
        · intro z hz
          have hh := hstate z hz.1.le (hclosed z (Ioo_subset_Icc_self hz))
          exact mul_nonpos_of_nonneg_of_nonpos (by unfold X; exact mul_nonneg hh.1.le (sub_nonneg.mpr hh.2.le))
            (hGnon (m z) (hclosed z (Ioo_subset_Icc_self hz)))
      rw [hstart.2] at hxle
      linarith [hreturn.2]
    · refine ⟨t,hst,hml,?_,hmBefore⟩
      have hh := (hstate t hst.le (hclosed t ⟨hst.le,le_rfl⟩)).2
      unfold shootingW
      rw [hml,hFl]
      linarith
  · push Not at hex
    have hclosed : ∀ z≥s,m z∈Icc a l := by
      intro z hz
      rcases eq_or_lt_of_le hz with h|h
      · rw [← h,hstart.1]; exact ⟨le_rfl,ha.2.le⟩
      · by_cases hz' : z≤u
        · exact Ioo_subset_Icc_self (hinside z ⟨h,hz'⟩)
        · exact ⟨(hex z (le_of_not_ge hz')).1.le,(hex z (le_of_not_ge hz')).2.le⟩
    have hxanti : ∀ t≥s,x t≤x s := by
      intro t ht
      apply path_antitone x (fun z=>X (x z)*shootingG b H c η (m z)) s
        (fun z hz=>hxd z hz (hclosed z hz)) _ s t le_rfl ht
      intro z hz
      have hh := hstate z hz (hclosed z hz)
      exact mul_nonpos_of_nonneg_of_nonpos (by unfold X; exact mul_nonneg hh.1.le (sub_nonneg.mpr hh.2.le))
        (hGnon (m z) (hclosed z hz))
    have hWnon : ∀ t≥s,0≤shootingW b k x m t := by
      intro t ht
      have hh := hclosed t ht
      have hF' := hF.monotoneOn ⟨ha.1,lt_trans ha.2 hl⟩
        (show m t∈Ioo 0 b from ⟨lt_of_lt_of_le ha.1 hh.1,lt_of_le_of_lt hh.2 hl⟩) hh.1
      have hx' := hxanti t ht
      rw [hstart.2] at hx'
      unfold shootingW
      linarith
    have hmmono : ∀ v w,s≤v → v≤w → m v≤m w :=
      path_monotone m (shootingW b k x m) s (fun z hz=>hmd z hz (hclosed z hz)) hWnon
    have huInside := hinside u ⟨hu,le_rfl⟩
    let δ:=shootingF b k (m u)-shootingF b k a
    have hδ : 0<δ := sub_pos.mpr (hF ⟨ha.1,lt_trans ha.2 hl⟩
      ⟨lt_trans ha.1 huInside.1,lt_trans huInside.2 hl⟩ huInside.1)
    have hW : ∀ t≥u,δ≤shootingW b k x m t := by
      intro t ht
      have hts := le_trans hu.le ht
      have hh := hclosed t hts
      have hM := hmmono u t hu.le ht
      have hF' := hF.monotoneOn ⟨lt_trans ha.1 huInside.1,lt_trans huInside.2 hl⟩
        ⟨lt_of_lt_of_le ha.1 hh.1,lt_of_le_of_lt hh.2 hl⟩ hM
      have hx' := hxanti t hts
      rw [hstart.2] at hx'
      unfold δ shootingW
      linarith
    let T:=u+2/δ
    have huT : u≤T := le_add_of_nonneg_right (div_nonneg (by norm_num) hδ.le)
    have hh := right_deriv_lower_bound m (shootingW b k x m) u T δ huT hcm.continuousOn
      (fun z hz=>(hmd z (le_trans hu.le hz.1.le) (hclosed z (le_trans hu.le hz.1.le))).hasDerivWithinAt)
      (fun z hz=>hW z hz.1.le)
    have he : δ*(T-u)=2 := by unfold T; field_simp [hδ.ne']; ring
    rw [he] at hh
    have hM := hclosed T (le_trans hu.le huT)
    exfalso
    linarith [hb.2,hl,ha.1,huInside.1,hM.2]

end
end ViramelisIV
#print axioms ViramelisIV.shooting_lower_endpoint_escape
