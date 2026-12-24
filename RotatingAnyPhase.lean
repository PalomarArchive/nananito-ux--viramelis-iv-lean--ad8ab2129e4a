module
public import RotatingQuarterClosed

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem rotating_reaches_negative_vertical (x y A B : ℝ→ℝ) (s δ L : ℝ)
    (hδ : 0<δ) (hs : x s≠0 ∨ y s≠0)
    (hcx : Continuous x) (hcy : Continuous y)
    (hA : ∀ t≥s, δ≤A t) (hB : ∀ t≥s, δ≤B t)
    (hbound : ∀ t≥s, |x t|≤L ∧ |y t|≤L)
    (hxd : ∀ t≥s, HasDerivAt x (A t*y t) t)
    (hyd : ∀ t≥s, HasDerivAt y (-B t*x t) t) :
    ∃ t>s,x t=0 ∧ y t<0 := by
  have hnxd : ∀ t≥s, HasDerivAt (fun u=>-x u) (A t*(-y t)) t := by
    intro t ht
    convert (hxd t ht).neg using 1; ring
  have hnyd : ∀ t≥s, HasDerivAt (fun u=>-y u) (B t*x t) t := by
    intro t ht
    convert (hyd t ht).neg using 1; ring
  have go1 (r : ℝ) (hr : s≤r) (hx : x r≤0) (hy : y r<0) :
      ∃ t>r,x t<0 ∧ y t=0 :=
    rotating_quarter_crossing_closed_start x y A B r δ L hδ ⟨hx,hy⟩ hcx hcy
      (fun t ht=>hA t (le_trans hr ht)) (fun t ht=>hB t (le_trans hr ht))
      (fun t ht=>le_trans (le_abs_self _) (hbound t (le_trans hr ht)).2)
      (fun t ht=>hxd t (le_trans hr ht)) (fun t ht=>hyd t (le_trans hr ht))
  have go2 (r : ℝ) (hr : s≤r) (hx : x r<0) (hy : 0≤y r) :
      ∃ t>r,x t=0 ∧ 0<y t := by
    obtain ⟨t,ht,hy',hx'⟩ := rotating_quarter_crossing_closed_start (fun u=>-y u) x B A r δ L hδ
      ⟨neg_nonpos.mpr hy,hx⟩ hcy.neg hcx (fun t ht=>hB t (le_trans hr ht))
      (fun t ht=>hA t (le_trans hr ht)) (fun t ht=>le_trans (le_abs_self _) (hbound t (le_trans hr ht)).1)
      (fun t ht=>hnyd t (le_trans hr ht)) (fun t ht=>by convert hxd t (le_trans hr ht) using 1; ring)
    exact ⟨t,ht,hx',by linarith⟩
  have go3 (r : ℝ) (hr : s≤r) (hx : 0≤x r) (hy : 0<y r) :
      ∃ t>r,0<x t ∧ y t=0 := by
    obtain ⟨t,ht,hx',hy'⟩ := rotating_quarter_crossing_closed_start (fun u=>-x u) (fun u=>-y u) A B r δ L hδ
      ⟨neg_nonpos.mpr hx,neg_neg_of_pos hy⟩ hcx.neg hcy.neg
      (fun t ht=>hA t (le_trans hr ht)) (fun t ht=>hB t (le_trans hr ht))
      (fun t ht=>le_trans (neg_le_abs _) (hbound t (le_trans hr ht)).2)
      (fun t ht=>hnxd t (le_trans hr ht)) (fun t ht=>by convert hnyd t (le_trans hr ht) using 1; ring)
    exact ⟨t,ht,by linarith,by linarith⟩
  have go4 (r : ℝ) (hr : s≤r) (hx : 0<x r) (hy : y r≤0) :
      ∃ t>r,x t=0 ∧ y t<0 := by
    obtain ⟨t,ht,hy',hx'⟩ := rotating_quarter_crossing_closed_start y (fun u=>-x u) B A r δ L hδ
      ⟨hy,neg_neg_of_pos hx⟩ hcy hcx.neg
      (fun t ht=>hB t (le_trans hr ht)) (fun t ht=>hA t (le_trans hr ht))
      (fun t ht=>le_trans (neg_le_abs _) (hbound t (le_trans hr ht)).1)
      (fun t ht=>by convert hyd t (le_trans hr ht) using 1; ring) (fun t ht=>by convert hnxd t (le_trans hr ht) using 1; ring)
    exact ⟨t,ht,by linarith,hy'⟩
  have h3 (r : ℝ) (hr : s≤r) (hx : 0≤x r) (hy : 0<y r) : ∃ t>r,x t=0 ∧ y t<0 := by
    obtain ⟨u,hu,hx',hy'⟩:=go3 r hr hx hy
    obtain ⟨t,ht,hx'',hy''⟩:=go4 u (le_trans hr hu.le) hx' hy'.le
    exact ⟨t,lt_trans hu ht,hx'',hy''⟩
  have h2 (r : ℝ) (hr : s≤r) (hx : x r<0) (hy : 0≤y r) : ∃ t>r,x t=0 ∧ y t<0 := by
    obtain ⟨u,hu,hx',hy'⟩:=go2 r hr hx hy
    obtain ⟨t,ht,hx'',hy''⟩:=h3 u (le_trans hr hu.le) hx'.ge hy'
    exact ⟨t,lt_trans hu ht,hx'',hy''⟩
  by_cases hx : x s≤0
  · by_cases hy : y s<0
    · obtain ⟨u,hu,hx',hy'⟩:=go1 s le_rfl hx hy
      obtain ⟨t,ht,hx'',hy''⟩:=h2 u hu.le hx' hy'.ge
      exact ⟨t,lt_trans hu ht,hx'',hy''⟩
    · have hy' := le_of_not_gt hy
      rcases eq_or_lt_of_le hx with h|h
      · have hy'' : 0<y s := lt_of_le_of_ne hy' (Ne.symm (hs.resolve_left (fun hn=>hn h)))
        exact h3 s le_rfl h.ge hy''
      · exact h2 s le_rfl h hy'
  · have hx' := lt_of_not_ge hx
    by_cases hy : 0<y s
    · exact h3 s le_rfl hx'.le hy
    · exact go4 s le_rfl hx' (le_of_not_gt hy)

end
end ViramelisIV
#print axioms ViramelisIV.rotating_reaches_negative_vertical