module
public import RotatingQuarter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem rotating_first_quarter (x y A B : ℝ→ℝ) (s δ L : ℝ)
    (hδ : 0<δ) (hs : x s=0 ∧ y s<0)
    (hcx : Continuous x) (hcy : Continuous y)
    (hA : ∀ t≥s, δ≤A t) (hB : ∀ t≥s, δ≤B t)
    (hbound : ∀ t≥s, y t≤L)
    (hxd : ∀ t≥s, HasDerivAt x (A t*y t) t)
    (hyd : ∀ t≥s, HasDerivAt y (-B t*x t) t) :
    ∃ T>s, x T<0 ∧ y T=0 ∧
      (∀ t∈Ico s T,y t<0) ∧ (∀ t∈Ioc s T,x t<0) := by
  obtain ⟨U,hu,_,hyu⟩:=rotating_quarter_crossing x y A B s δ L hδ hs hcx hcy hA hB hbound hxd hyd
  let S:= Icc s U ∩ y ⁻¹' ({0}:Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hcy)
  obtain ⟨T,hT⟩:=hcS.exists_isLeast ⟨U,⟨⟨hu.le,le_rfl⟩,hyu⟩⟩
  have he:y T=0 := hT.1.2
  have hsT:s<T := lt_of_le_of_ne hT.1.1.1 (by intro h; rw [←h] at he; linarith [hs.2])
  have hyneg : ∀ t∈Ico s T,y t<0 := by
    intro t ht
    by_contra hn
    push Not at hn
    obtain ⟨w,hw,hw'⟩:=intermediate_value_Icc ht.1 hcy.continuousOn (show (0:ℝ)∈Icc (y s) (y t) from ⟨hs.2.le,hn⟩)
    have hwS:w∈S := ⟨⟨hw.1,le_trans hw.2 (le_trans ht.2.le hT.1.1.2)⟩,hw'⟩
    linarith [hT.2 hwS,hw.2,ht.2]
  have hxneg : ∀ t∈Ioc s T,x t<0 := by
    intro t ht
    have hh:=derivative_negative_endpoint x (fun u=>A u*y u) s t ht.1 hcx.continuousOn
      (fun z hz=>hxd z hz.1.le)
      (fun z hz=>mul_neg_of_pos_of_neg (lt_of_lt_of_le hδ (hA z hz.1.le)) (hyneg z ⟨hz.1.le,lt_of_lt_of_le hz.2 ht.2⟩))
    linarith [hs.1]
  exact ⟨T,hsT,hxneg T ⟨hsT,le_rfl⟩,he,hyneg,hxneg⟩

end
end ViramelisIV
#print axioms ViramelisIV.rotating_first_quarter
