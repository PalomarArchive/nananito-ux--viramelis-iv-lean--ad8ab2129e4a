module
public import ShootingSign
public import ActiveInvariance

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem positive_crossing_impossible_interval (f : ℝ→ℝ) (s t b : ℝ)
    (hst : s≤t) (hc : ContinuousOn f (Icc s t)) (hstart : b<f s)
    (hder : ∀ u∈Icc s t, f u=b → ∃ v>0,HasDerivAt f v u) :
    b<f t := by
  by_contra hn
  push Not at hn
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' hst hc (show b∈Icc (f t) (f s) from ⟨hn,hstart.le⟩)
  let S:= Icc s t ∩ f ⁻¹' ({b}:Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hzS : z∈S := ⟨hz,hz'⟩
  obtain ⟨u,hu⟩ := hcS.exists_isLeast ⟨z,hzS⟩
  have hus : s≤u := hu.1.1.1
  have hut : u≤t := hu.1.1.2
  have hfu : f u=b := hu.1.2
  have hus' : s<u := by
    apply lt_of_le_of_ne hus
    intro he
    rw [← he] at hfu
    linarith
  obtain ⟨v,hv,hd⟩ := hder u ⟨hus,hut⟩ hfu
  have hlim : Tendsto (slope f u) (𝓝[<] u) (𝓝 v) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono u fun a ha=>ne_of_lt ha)
  have he := (tendsto_order.mp hlim).1 0 hv
  have hbefore : ∀ᶠ a : ℝ in 𝓝[<] u,a<u := self_mem_nhdsWithin
  have hafter : ∀ᶠ a : ℝ in 𝓝[<] u,s<a := nhdsWithin_le_nhds (Ioi_mem_nhds hus')
  have hex := ((he.and hbefore).and hafter).exists
  obtain ⟨a,⟨ha,hau⟩,hsa⟩ := hex
  rw [slope_def_field,hfu] at ha
  have hfa : f a<b := by
    rcases div_pos_iff.mp ha with h|h
    · linarith [h.2]
    · linarith [h.1]
  have hc' : ContinuousOn f (Icc s a) := hc.mono (Icc_subset_Icc_right (le_trans hau.le hut))
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' hsa.le hc' (show b∈Icc (f a) (f s) from ⟨hfa.le,hstart.le⟩)
  have hwS : w∈S := ⟨⟨hw.1,le_trans hw.2 (le_trans hau.le hut)⟩,hw'⟩
  have hmin := hu.2 hwS
  linarith [hw.2]

theorem positive_derivative_right_of_zero (f : ℝ→ℝ) (s t v : ℝ)
    (hst : s<t) (hv : 0<v) (hd : HasDerivAt f v s) (hzero : f s=0) :
    ∃ a∈Ioo s t,0<f a := by
  have hlim : Tendsto (slope f s) (𝓝[>] s) (𝓝 v) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono s fun a ha=>ne_of_gt ha)
  have he := (tendsto_order.mp hlim).1 0 hv
  have hafter : ∀ᶠ a : ℝ in 𝓝[>] s,s<a := self_mem_nhdsWithin
  have hbefore : ∀ᶠ a : ℝ in 𝓝[>] s,a<t := nhdsWithin_le_nhds (Iio_mem_nhds hst)
  obtain ⟨a,⟨ha,hsa⟩,hat⟩ := ((he.and hafter).and hbefore).exists
  refine ⟨a,⟨hsa,hat⟩,?_⟩
  rw [slope_def_field,hzero,sub_zero] at ha
  exact (div_pos_iff.mp ha).resolve_right (by intro h; linarith [h.2]) |>.1

theorem positive_crossing_unique_zero (f : ℝ→ℝ) (L R : ℝ)
    (hc : ContinuousOn f (Ioo L R))
    (hder : ∀ u∈Ioo L R, f u=0 → ∃ v>0,HasDerivAt f v u) :
    ∀ a∈Ioo L R, ∀ b∈Ioo L R, f a=0 → f b=0 → a=b := by
  have hn (a b : ℝ) (ha : a∈Ioo L R) (hb : b∈Ioo L R) (hfa : f a=0) (hfb : f b=0) : ¬ a<b := by
    intro hab
    obtain ⟨v,hv,hd⟩ := hder a ha hfa
    obtain ⟨c,hc',hfc⟩ := positive_derivative_right_of_zero f a b v hab hv hd hfa
    have hsub : Icc c b ⊆ Ioo L R := by intro z hz; exact ⟨lt_of_lt_of_le (lt_trans ha.1 hc'.1) hz.1,lt_of_le_of_lt hz.2 hb.2⟩
    have h := positive_crossing_impossible_interval f c b 0 hc'.2.le (hc.mono hsub) hfc
      (fun z hz hzero=>hder z (hsub hz) hzero)
    linarith
  intro a ha b hb hfa hfb
  exact le_antisymm (le_of_not_gt (hn b a hb ha hfb hfa)) (le_of_not_gt (hn a b ha hb hfa hfb))

theorem shooting_connection_unique (J : ℝ→ℝ) (Dl k0 : ℝ)
    (hcont : ContinuousOn J (Ioo Dl k0))
    (htrans : ∀ k∈Ioo Dl k0,J k=0 → ∃ Ik El wl : ℝ, 0<Ik ∧ 0<El ∧ 0<wl ∧
        HasDerivAt J (Ik/(El*wl)) k) :
    ∀ a∈Ioo Dl k0, ∀ b∈Ioo Dl k0, J a=0 → J b=0 → a=b := by
  apply positive_crossing_unique_zero J Dl k0 hcont
  intro k hk hzero
  obtain ⟨Ik,El,wl,hIk,hEl,hwl,hd⟩ := htrans k hk hzero
  exact ⟨Ik/(El*wl),div_pos hIk (mul_pos hEl hwl),hd⟩

theorem shooting_connection_exists_unique (J : ℝ→ℝ) (Dl k0 : ℝ)
    (hcont : ContinuousOn J (Ioo Dl k0))
    (htrans : ∀ k∈Ioo Dl k0,J k=0 → ∃ Ik El wl : ℝ, 0<Ik ∧ 0<El ∧ 0<wl ∧
        HasDerivAt J (Ik/(El*wl)) k)
    (hbracket : ∃ a∈Ioo Dl k0, ∃ b∈Ioo Dl k0, a<b ∧ J a<0 ∧ 0<J b) :
    ∃! k, k∈Ioo Dl k0 ∧ J k=0 := by
  obtain ⟨a,ha,b,hb,hab,hJa,hJb⟩ := hbracket
  have hsub : Icc a b ⊆ Ioo Dl k0 := by
    intro z hz
    exact ⟨lt_of_lt_of_le ha.1 hz.1,lt_of_le_of_lt hz.2 hb.2⟩
  obtain ⟨k,hk,hJ⟩ := intermediate_value_Icc hab.le (hcont.mono hsub) (show (0:ℝ)∈Icc (J a) (J b) from ⟨hJa.le,hJb.le⟩)
  refine ⟨k,⟨hsub hk,hJ⟩,?_⟩
  intro y hy
  exact shooting_connection_unique J Dl k0 hcont htrans y hy.1 k (hsub hk) hy.2 hJ

theorem shooting_sign_after_connection (J : ℝ→ℝ) (Dl k0 r : ℝ)
    (hcont : ContinuousOn J (Ioo Dl k0)) (hr : r∈Ioo Dl k0) (hJr : J r=0)
    (htrans : ∀ k∈Ioo Dl k0,J k=0 → ∃ v>0,HasDerivAt J v k)
    (t : ℝ) (ht : t∈Ioo Dl k0) (hrt : r<t) :
    0<J t := by
  obtain ⟨v,hv,hd⟩ := htrans r hr hJr
  obtain ⟨c,hc,hJc⟩ := positive_derivative_right_of_zero J r t v hrt hv hd hJr
  have hsub : Icc c t ⊆ Ioo Dl k0 := by
    intro z hz
    exact ⟨lt_of_lt_of_le (lt_trans hr.1 hc.1) hz.1,lt_of_le_of_lt hz.2 ht.2⟩
  exact positive_crossing_impossible_interval J c t 0 hc.2.le (hcont.mono hsub) hJc
    (fun z hz hzero=>htrans z (hsub hz) hzero)

theorem shooting_sign_before_connection (J : ℝ→ℝ) (Dl k0 r : ℝ)
    (hcont : ContinuousOn J (Ioo Dl k0)) (hr : r∈Ioo Dl k0) (hJr : J r=0)
    (htrans : ∀ k∈Ioo Dl k0,J k=0 → ∃ v>0,HasDerivAt J v k)
    (t : ℝ) (ht : t∈Ioo Dl k0) (htr : t<r) :
    J t<0 := by
  by_contra hn
  push Not at hn
  have hne : J t≠0 := by
    intro hzero
    exact htr.ne (positive_crossing_unique_zero J Dl k0 hcont htrans t ht r hr hzero hJr)
  have hJt : 0<J t := lt_of_le_of_ne hn (Ne.symm hne)
  have hsub : Icc t r ⊆ Ioo Dl k0 := by
    intro z hz
    exact ⟨lt_of_lt_of_le ht.1 hz.1,lt_of_le_of_lt hz.2 hr.2⟩
  have h := positive_crossing_impossible_interval J t r 0 htr.le (hcont.mono hsub) hJt
    (fun z hz hzero=>htrans z (hsub hz) hzero)
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.positive_crossing_impossible_interval
#print axioms ViramelisIV.positive_derivative_right_of_zero
#print axioms ViramelisIV.positive_crossing_unique_zero
#print axioms ViramelisIV.shooting_connection_unique
#print axioms ViramelisIV.shooting_connection_exists_unique
#print axioms ViramelisIV.shooting_sign_after_connection
#print axioms ViramelisIV.shooting_sign_before_connection
