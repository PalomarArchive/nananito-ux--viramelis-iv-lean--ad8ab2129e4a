module
public import ShootingConnectionIntegrals

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem unstable_linear_upper_bound (y A B : ℝ→ℝ) (s r d L : ℝ)
    (hd : 0<d) (hA : ∀ t≥s,0≤A t) (hB : ∀ t≥s,d≤A t*r+B t)
    (hbound : ∀ t≥s,y t≤L) (hc : Continuous y)
    (hder : ∀ t≥s,HasDerivAt y (A t*y t+B t) t) :
    ∀ t≥s,y t≤r := by
  intro t ht
  by_contra hn
  push Not at hn
  have hstay : ∀ u≥t,r<y u := by
    intro u hu
    exact positive_crossing_impossible_interval y t u r hu hc.continuousOn hn
      (fun z hz he=>⟨A z*y z+B z,by rw [he]; exact lt_of_lt_of_le hd (hB z (le_trans ht hz.1)),hder z (le_trans ht hz.1)⟩)
  let U:=t+(|L-y t|+1)/d
  have htU : t<U := by unfold U; linarith [div_pos (show 0 < |L-y t|+1 by linarith [abs_nonneg (L-y t)]) hd]
  have hderge : ∀ z∈Ioo t U,d≤A z*y z+B z := by
    intro z hz
    have h := mul_le_mul_of_nonneg_left (hstay z hz.1.le).le (hA z (le_trans ht hz.1.le))
    linarith [hB z (le_trans ht hz.1.le)]
  have hh := right_deriv_lower_bound y (fun z=>A z*y z+B z) t U d htU.le hc.continuousOn
    (fun z hz=>(hder z (le_trans ht hz.1.le)).hasDerivWithinAt) hderge
  have he : d*(U-t)=|L-y t|+1 := by unfold U; field_simp [hd.ne']; ring
  nlinarith [hbound U (le_trans ht htU.le),le_abs_self (L-y t)]

theorem unstable_linear_lower_bound (y A B : ℝ→ℝ) (s r d L : ℝ)
    (hd : 0<d) (hA : ∀ t≥s,0≤A t) (hB : ∀ t≥s,A t*r+B t≤-d)
    (hbound : ∀ t≥s,L≤y t) (hc : Continuous y)
    (hder : ∀ t≥s,HasDerivAt y (A t*y t+B t) t) :
    ∀ t≥s,r≤y t := by
  have hh := unstable_linear_upper_bound (fun t=>-y t) A (fun t=>-B t) s (-r) d (-L) hd hA
    (fun t ht=>by linarith [hB t ht]) (fun t ht=>neg_le_neg (hbound t ht)) hc.neg
    (fun t ht=>by convert (hder t ht).neg using 1; ring)
  intro t ht
  linarith [hh t ht]

theorem bounded_unstable_linear_limit (y A : ℝ→ℝ) (s L U α : ℝ)
    (hα : 0<α) (hlim : Tendsto A atTop (𝓝 α))
    (hbound : ∀ t≥s,L≤y t ∧ y t≤U) (hc : Continuous y)
    (hder : ∀ t≥s,HasDerivAt y (A t*y t-1) t) :
    Tendsto y atTop (𝓝 (1/α)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r:=1/α
  let rp:=r+ε/2
  let rm:=r-ε/2
  have hr : α*r=1 := by unfold r; field_simp [hα.ne']
  have hRp : α*rp-1=α*ε/2 := by unfold rp; nlinarith
  have hRm : α*rm-1= -(α*ε/2) := by unfold rm; nlinarith
  have hδ : 0<α*ε/4 := by positivity
  have hApos : ∀ᶠ t in atTop,0≤A t := Filter.Eventually.mono (hlim (Ioi_mem_nhds hα)) (fun _ ht=>ht.le)
  have hUp : ∀ᶠ t in atTop,α*ε/4≤A t*rp-1 := by
    have h := (hlim.mul_const rp).sub_const 1
    rw [hRp] at h
    exact Filter.Eventually.mono (h (Ioi_mem_nhds (show α*ε/4<α*ε/2 by nlinarith [mul_pos hα hε]))) (fun _ ht=>ht.le)
  have hDown : ∀ᶠ t in atTop,A t*rm-1≤ -(α*ε/4) := by
    have h := (hlim.mul_const rm).sub_const 1
    rw [hRm] at h
    exact Filter.Eventually.mono (h (Iio_mem_nhds (show -(α*ε/2)< -(α*ε/4) by nlinarith [mul_pos hα hε]))) (fun _ ht=>ht.le)
  obtain ⟨S,hS⟩ := eventually_atTop.mp ((hApos.and hUp).and hDown)
  let s':=max S s
  have hs' : s≤s' := le_max_right _ _
  have hS' (t : ℝ) (ht : s'≤t) := hS t (le_trans (le_max_left S s) ht)
  have hUpper := unstable_linear_upper_bound y A (fun _=>-1) s' rp (α*ε/4) U hδ
    (fun t ht=>(hS' t ht).1.1) (fun t ht=>(hS' t ht).1.2) (fun t ht=>(hbound t (le_trans hs' ht)).2) hc
    (fun t ht=>hder t (le_trans hs' ht))
  have hLower := unstable_linear_lower_bound y A (fun _=>-1) s' rm (α*ε/4) L hδ
    (fun t ht=>(hS' t ht).1.1) (fun t ht=>(hS' t ht).2) (fun t ht=>(hbound t (le_trans hs' ht)).1) hc
    (fun t ht=>hder t (le_trans hs' ht))
  filter_upwards [eventually_ge_atTop s'] with t ht
  rw [Real.dist_eq]
  change |y t-r|<ε
  have hh : r-ε/2≤y t:=hLower t ht
  have hh' : y t≤r+ε/2:=hUpper t ht
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end
end ViramelisIV
#print axioms ViramelisIV.unstable_linear_upper_bound
#print axioms ViramelisIV.unstable_linear_lower_bound
#print axioms ViramelisIV.bounded_unstable_linear_limit
