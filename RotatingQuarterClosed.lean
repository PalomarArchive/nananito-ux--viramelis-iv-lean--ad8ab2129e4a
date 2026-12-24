module
public import RotatingFull

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem rotating_quarter_crossing_closed_start (x y A B : ℝ→ℝ) (s δ L : ℝ)
    (hδ : 0<δ) (hs : x s≤0 ∧ y s<0)
    (hcx : Continuous x) (hcy : Continuous y)
    (hA : ∀ t≥s, δ≤A t) (hB : ∀ t≥s, δ≤B t)
    (hbound : ∀ t≥s, y t≤L)
    (hxd : ∀ t≥s, HasDerivAt x (A t*y t) t)
    (hyd : ∀ t≥s, HasDerivAt y (-B t*x t) t) :
    ∃ t>s, x t<0 ∧ y t=0 := by
  have hex : ∃ v≥s,x v<0 ∧ y v<0 := by
    rcases eq_or_lt_of_le hs.1 with h|h
    · have hn : ∀ᶠ u in 𝓝 s, y u<0 := hcy.continuousAt (Iio_mem_nhds hs.2)
      obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hn
      obtain ⟨v,hv,hv'⟩ := positive_derivative_right_of_zero (fun t=>-x t) s (s+ε) (-(A s*y s))
        (by linarith) (neg_pos.mpr (mul_neg_of_pos_of_neg (lt_of_lt_of_le hδ (hA s le_rfl)) hs.2))
        (hxd s le_rfl).neg (by simp [h])
      exact ⟨v,hv.1.le,by linarith,hball (by rw [Metric.mem_ball,Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩)⟩
    · exact ⟨s,le_rfl,h,hs.2⟩
  obtain ⟨v,hv,hxv,hyv⟩ := hex
  have hhit : ∃ t≥v,y t=0 := by
    by_contra hn
    push Not at hn
    have hyneg : ∀ t≥v,y t<0 := by
      intro t ht
      by_contra hh
      push Not at hh
      obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht hcy.continuousOn (show (0:ℝ)∈Icc (y v) (y t) from ⟨hyv.le,hh⟩)
      exact hn u hu.1 hu'
    have hxl : ∀ t≥v,x t≤x v := by
      intro t ht
      rcases eq_or_lt_of_le ht with he|he
      · rw [←he]
      · exact derivative_nonpositive_endpoint x (fun u=>A u*y u) v t he hcx.continuousOn
          (fun u hu=>hxd u (le_trans hv hu.1.le))
          (fun u hu=>mul_nonpos_of_nonneg_of_nonpos (le_trans hδ.le (hA u (le_trans hv hu.1.le))) (hyneg u hu.1.le).le)
    let d:=δ*(-x v)
    have hd : 0<d := mul_pos hδ (by linarith)
    let T:=v+(|L-y v|+1)/d
    have hvT : v<T := by unfold T; linarith [div_pos (show 0 < |L-y v|+1 by linarith [abs_nonneg (L-y v)]) hd]
    have hder : ∀ t∈Ioo v T, 0≤ -B t*x t-d := by
      intro t ht
      have hbt:=hB t (le_trans hv ht.1.le)
      have hxt:=hxl t ht.1.le
      unfold d
      have h1:=mul_nonneg (sub_nonneg.mpr hbt) (show 0≤ -x t by linarith)
      have h2:=mul_nonneg hδ.le (show 0≤x v-x t by linarith)
      nlinarith
    have hinc := derivative_nonpositive_endpoint (fun t=>-(y t-d*t)) (fun t=>-(-B t*x t-d)) v T hvT
      (by fun_prop) (fun u hu=>by convert ((hyd u (le_trans hv hu.1.le)).sub ((hasDerivAt_id u).const_mul d)).neg using 1 <;> first | rfl | simp only [mul_one])
      (fun u hu=>neg_nonpos.mpr (hder u hu))
    have hdt : d*(T-v)=|L-y v|+1 := by unfold T; field_simp [hd.ne']; ring
    nlinarith [hbound T (le_trans hv hvT.le),le_abs_self (L-y v)]
  obtain ⟨T,hT,hYT⟩ := hhit
  let S:= Icc v T ∩ y ⁻¹' ({0}:Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hcy)
  obtain ⟨t,ht⟩ := hcS.exists_isLeast ⟨T,⟨⟨hT,le_rfl⟩,hYT⟩⟩
  have hvT' : v<t := lt_of_le_of_ne ht.1.1.1 (by intro he; have hh : y t=0 := ht.1.2; rw [←he] at hh; linarith)
  have hyt : y t=0 := ht.1.2
  have hybefore : ∀ u∈Ioo v t,y u<0 := by
    intro u hu
    by_contra hn
    push Not at hn
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hu.1.le hcy.continuousOn (show (0:ℝ)∈Icc (y v) (y u) from ⟨hyv.le,hn⟩)
    have hwS : w∈S := ⟨⟨hw.1,le_trans hw.2 (le_trans hu.2.le ht.1.1.2)⟩,hw'⟩
    linarith [ht.2 hwS,hw.2,hu.2]
  have hxt := derivative_nonpositive_endpoint x (fun u=>A u*y u) v t hvT' hcx.continuousOn
    (fun u hu=>hxd u (le_trans hv hu.1.le))
    (fun u hu=>mul_nonpos_of_nonneg_of_nonpos (le_trans hδ.le (hA u (le_trans hv hu.1.le))) (hybefore u hu).le)
  exact ⟨t,lt_of_le_of_lt hv hvT',lt_of_le_of_lt hxt hxv,hyt⟩

end
end ViramelisIV
#print axioms ViramelisIV.rotating_quarter_crossing_closed_start