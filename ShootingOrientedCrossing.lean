module
public import ShootingFixedFamilySensitivity
public import PerturbedGraphValid
public import ClippedNearbyInside
public import ClippedSectionOutcome

@[expose] public section


open Set Filter Metric MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 2000000

theorem positive_derivative_local_sign (J : ℝ→ℝ) (v : ℝ)
    (hv : 0<v) (h0 : J 0=0) (hd : HasDerivAt J v 0) :
    ∃ δ>0,∀ p,|p|<δ → (p<0 → J p<0) ∧ (0<p → 0<J p) := by
  have hh : Tendsto (slope J 0) (𝓝[≠] (0:ℝ)) (𝓝 v) := hd.tendsto_slope
  have he : ∀ᶠ p in 𝓝[≠] (0:ℝ),0<slope J 0 p := hh (Ioi_mem_nhds hv)
  have he' := eventually_nhdsWithin_iff.mp he
  obtain ⟨δ,hδ,hδB⟩ := Metric.eventually_nhds_iff.mp he'
  refine ⟨δ,hδ,?_⟩
  intro p hp
  have hdist : dist p 0<δ := by simpa [Real.dist_eq] using hp
  constructor
  · intro hn
    have hh := hδB hdist (show p∈({0}:Set ℝ)ᶜ from hn.ne)
    rw [slope_def_field,h0,sub_zero,sub_zero] at hh
    exact (div_pos_iff.mp hh).resolve_left (by intro h; linarith [h.2]) |>.1
  · intro hp'
    have hh := hδB hdist (show p∈({0}:Set ℝ)ᶜ from hp'.ne')
    rw [slope_def_field,h0,sub_zero,sub_zero] at hh
    exact (div_pos_iff.mp hh).resolve_right (by intro h; linarith [h.2]) |>.1

theorem shooting_connection_oriented_crossing
    (Z : ℝ→ℝ→ℝ×ℝ) (A N a b l H c η hi k : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A ∧ A<a) (ha : 0<a ∧ a<l) (hl : l<N ∧ N<b)
    (hab : 2*b=1+a) (hη : 0<η) (hf : activeF b H c l=0)
    (hhi : hi∈Ioo (shootingDl a l) (shootingK0 b)) (hnHi : shootingN a hi<N)
    (hk : k∈Ioo (shootingDl a l) hi)
    (hZ : ∀ j,Z j 0=(shootingF b j a,a) ∧
        ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t)
    (hconn : shootingConnection Z a k) (hinside : ∀ t>0,(Z k t).2∈Ioo a (shootingN a k)) :
    ∃ δ>0,
      (∀ j∈Ioo (k-δ) k,j∈Ioo (shootingDl a l) hi → j∈robustEscape (fun q t=>(Z q t).2) (shootingN a) a) ∧
      (∀ j∈Ioo k (k+δ),j∈Ioo (shootingDl a l) hi → j∈robustReturn (fun q t=>(Z q t).2) (shootingN a) a) := by
  let x:=fun t=>(Z k t).1
  let m:=fun t=>(Z k t).2
  let n:=shootingN a k
  have hk' : k∈Ioo (shootingDl a l) (shootingK0 b) := ⟨hk.1,lt_trans hk.2 hhi.2⟩
  have geom := shooting_parameter_geometry a b l k ha (lt_trans hl.1 hl.2) hb.2 hab hk'
  have geomHi := shooting_parameter_geometry a b l hi ha (lt_trans hl.1 hl.2) hb.2 hab hhi
  have hFa : 0<shootingF b k a ∧ shootingF b k a<1 := ⟨lt_trans (by linarith [geom.1]) geom.2.2.2.2.2.2.2.2.1,geom.2.2.2.2.2.2.2.2.2⟩
  have hln : l<n := geom.2.2.2.2.2.1
  have hnB : n<b := geom.2.2.2.2.2.2.1
  have hk1 : k<1 := geom.2.2.2.1
  have hFn : shootingF b k n=1 := geom.2.2.2.2.2.2.2.1
  have hnN : n<N := lt_trans (shootingN_strictMono a ha.1 (show k∈Iio 1 from hk1) (show hi∈Iio 1 from geomHi.2.2.2.1) hk.2) hnHi
  have hAN : A≤N := by linarith [hA.2,ha.2,hl.1]
  obtain ⟨hcx,hcm,hxin,hstart,hxd,hmd⟩ := clipped_shooting_family_coordinates Z A N a b H c k η hb hA.1 hAN hl.2 hη hFa hZ
  change m 0=a ∧ x 0=shootingF b k a at hstart
  have hsub : Icc a n⊆Icc A N := Icc_subset_Icc hA.2.le hnN.le
  have hstate' (t : ℝ) (ht : 0≤t) : a≤m t ∧ m t<n := by
    rcases eq_or_lt_of_le ht with h|h
    · rw [←h,hstart.1]; exact ⟨le_rfl,lt_trans ha.2 hln⟩
    · exact ⟨(hinside t h).1.le,(hinside t h).2⟩
  have hstate (t : ℝ) (ht : 0≤t) : (0<x t ∧ x t<1) ∧ m t∈Icc a n :=
    ⟨hxin t ht,(hstate' t ht).1,(hstate' t ht).2.le⟩
  have hxd' (t : ℝ) (ht : 0≤t) := hxd t ht (hsub (hstate t ht).2)
  have hmd' (t : ℝ) (ht : 0≤t) := hmd t ht (hsub (hstate t ht).2)
  have hw := shooting_connection_w_positive x m 0 a b l n H c k η hb ha ⟨hln,hnB⟩ hη hk'.2 hf hFn
    (fun t ht=>⟨hxin t ht,hstate' t ht⟩) (fun t ht=>(hinside t ht).1) hstart hxd' hmd' hconn.2
  obtain ⟨E,Ik,Ic,hE0,hEp,hEd,hIk,hIc,hIkL,hIcL⟩ := shooting_connection_integrals_positive x m a b l H c k η hb ha
    (lt_trans hl.1 hl.2) hab hη hf hk' hcx hcm ⟨hstart.1,hstart.2⟩ hxin hinside hxd' hmd' hw hconn.1 hconn.2
  have hElim := shooting_factor_decay E m 0 b k hb.1 hk'.2
    (fun t ht=>⟨hEp t,le_trans ha.1.le (hstate t ht).2.1,lt_trans (hstate' t ht).2 hnB⟩) hEd
  have hIf (t : ℝ) (ht : 0≤t) : IntervalIntegrable (fun u=>E u*shootingH b (m u)*shootingG b H c η (m u)) volume 0 t := by
    have hEc : ContinuousOn E (Icc 0 t) := fun u hu=>(hEd u hu.1).continuousAt.continuousWithinAt
    have hHc : ContinuousOn (fun u=>shootingH b (m u)) (Icc 0 t) := fun u hu=>
      ((shootingH_derivative b (m u) (lt_trans (hstate' u hu.1).2 hnB).ne).continuousAt.comp hcm.continuousAt).continuousWithinAt
    have hGc : ContinuousOn (fun u=>shootingG b H c η (m u)) (Icc 0 t) := fun u hu=>
      ((shootingG_height_differentiable b H c η (m u) hb ⟨lt_of_lt_of_le ha.1 (hstate' u hu.1).1,lt_trans (hstate' u hu.1).2 hnB⟩ hη).continuousAt.comp hcm.continuousAt).continuousWithinAt
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (hEc.mul hHc).mul hGc
  have hIg (t : ℝ) (ht : 0≤t) : IntervalIntegrable (fun u=>E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) volume 0 t := by
    have hEc : ContinuousOn E (Icc 0 t) := fun u hu=>(hEd u hu.1).continuousAt.continuousWithinAt
    have hFc : ContinuousOn (fun u=>shootingF b k (m u)) (Icc 0 t) := fun u hu=>
      ((shootingF_derivative b k (m u) (lt_trans (hstate' u hu.1).2 hnB).ne).continuousAt.comp hcm.continuousAt).continuousWithinAt
    have hden : ContinuousOn (fun u=>η*M (m u)*(b-m u)) (Icc 0 t) := by unfold M; fun_prop
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (hEc.mul (hFc.sub hcx.continuousOn)).div hden (fun u hu=>by
      unfold M
      exact (mul_pos (mul_pos hη (mul_pos (lt_of_lt_of_le ha.1 (hstate' u hu.1).1) (sub_pos.mpr (lt_trans (lt_trans (hstate' u hu.1).2 hnB) hb.2))))
        (sub_pos.mpr (lt_trans (hstate' u hu.1).2 hnB))).ne')
  let Zp:=fun p=>Z (k+p)
  have hZp : ∀ p,Zp p 0=(shootingF b (k+1*p) a,a) ∧
      ∀ t,HasDerivAt (Zp p) (paramShooting b H c k η 1 0 (p,clampRect A N (Zp p t))) t := by
    intro p
    simpa [Zp,paramShooting,clippedShootingField,Function.comp_apply] using hZ (k+p)
  obtain ⟨S,ε,ρ,r,C,Y,hS,hε,hε1,hρ,hC,hr,hr0,hYb,hY,hdep,huS,huTiny,_,hbase,hgS,hJ0,hJd⟩ :=
    shooting_fixed_family_sensitivity Zp x m E a b l H c k η 1 0 Ik Ic A N hA.1 hA.2 hnN hl.2 hZp hb ha ⟨hln,hnB⟩
      hab hk'.2 hk1 hη hf hcx hcm ⟨hstart.2,hstart.1⟩ hstate hxd' hmd' hw hconn.1 hconn.2 hEp hEd hElim hIf hIg hIkL hIcL
  let y0:=1/(shootingSlope b k n+shootingG b H c η n)
  let L:=y0-r
  let U:=y0+r
  have hL : 0<L := by unfold L; linarith
  have hU : L≤U := by unfold L U; linarith
  obtain ⟨hd,δG,hδG,hG⟩ := perturbed_graph_valid Y a b l H c k η ε ρ L U hb ⟨lt_trans ha.1 ha.2,hln,hnB⟩ hab hk1 hη hf
    ⟨hε,hε1⟩ hρ hL hU hYb hY
  let d:=min ε ((n-l)/(2*U))
  have huD : 1-x S<d := by
    unfold d
    apply lt_min huS
    have hU0 : 0<U := lt_of_lt_of_le hL hU
    have hh := (lt_div_iff₀ (show 0<4*U by positivity)).mp huTiny
    apply (lt_div_iff₀ (show 0<2*U by positivity)).mpr
    nlinarith only [hh,mul_nonneg (sub_nonneg.mpr (hxin S hS.le).2.le) hU0.le,sub_pos.mpr hln]
  have hmS : l<m S := by
    have hm := (hstate S hS.le).2
    -- near-saddle height from g positivity
    exact (shooting_g_sign b H c η (m S) l hb hη ⟨lt_of_lt_of_le ha.1 hm.1,lt_of_le_of_lt hm.2 hnB⟩
      ⟨lt_trans ha.1 ha.2,lt_trans hln hnB⟩ hf).2.1.mp hgS
  obtain ⟨δI,hδI,hI⟩ := clipped_connection_nearby_inside_until Z A N a b l H c η k S hb hA ha ⟨hln,hnN,hl.2⟩
    hη hf hk1 hS hFa hZ hinside
  let J:=fun p=>shootingN a (k+p)-(1-(Zp p S).1)*Y p (Real.log ((1-(Zp p S).1)/ε))-(Zp p S).2
  have hJ0' : J 0=0 := by simpa only [J,one_mul] using hJ0
  have hJd' : HasDerivAt J (Ik/(E S*shootingG b H c η (m S))) 0 := by
    simpa only [J,one_mul,zero_mul,sub_zero] using hJd
  obtain ⟨δJ,hδJ,hJ⟩ := positive_derivative_local_sign J _ (div_pos hIk (mul_pos (hEp S) hgS)) hJ0' hJd'
  let e:=min (m S-l) (d-(1-x S))
  have he : 0<e := lt_min (sub_pos.mpr hmS) (sub_pos.mpr huD)
  let δ:=min (min δG δI) (min δJ (e/(C+1)))
  have hδ : 0<δ := lt_min (lt_min hδG hδI) (lt_min hδJ (div_pos he (by linarith)))
  have hlocal (p : ℝ) (hp : |p|<δ) (hpK : k+p∈Ioo (shootingDl a l) hi) :
      (J p<0 → k+p∈robustEscape (fun q t=>(Z q t).2) (shootingN a) a) ∧
      (0<J p → k+p∈robustReturn (fun q t=>(Z q t).2) (shootingN a) a) := by
    have hpG : |p|<δG := lt_of_lt_of_le hp (le_trans (min_le_left _ _) (min_le_left _ _))
    have hpI : |k+p-k|<δI := by rw [show k+p-k=p by ring]; exact lt_of_lt_of_le hp (le_trans (min_le_left _ _) (min_le_right _ _))
    have hpC : C*|p|<e := by
      have hh := (lt_div_iff₀ (show 0<C+1 by linarith)).mp (lt_of_lt_of_le hp (le_trans (min_le_right _ _) (min_le_right _ _)))
      nlinarith only [hh,abs_nonneg p]
    have hh := hdep p S ⟨hS.le,le_rfl⟩
    rw [hbase S ⟨hS.le,le_rfl⟩,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at hh
    change |(Z (k+p) S).1-x S|≤C*|p| ∧ |(Z (k+p) S).2-m S|≤C*|p| at hh
    have hm' : l<(Z (k+p) S).2 := by linarith [(abs_le.mp hh.2).1,show e≤m S-l from min_le_left _ _]
    have hu' : 1-(Z (k+p) S).1<d := by linarith [(abs_le.mp hh.1).1,show e≤d-(1-x S) from min_le_right _ _]
    obtain ⟨hlim,hgraph⟩ := hG p hpG
    let G:=fun u=>shootingN a (k+p)-u*Y p (Real.log (u/ε))
    have hc := clipped_section_outcome Z G A N a b l H c η hi (k+p) S d hb hA ha hl hab hη hf hhi hnHi hpK hZ
      hS (hI (k+p) hpI) hm' hu' hlim hgraph
    constructor
    · intro h
      exact hc.1 (by unfold J Zp at h; unfold G; linarith)
    · intro h
      exact hc.2 (by unfold J Zp at h; unfold G; linarith)
  refine ⟨δ,hδ,?_,?_⟩
  · intro j hj hjK
    let p:=j-k
    have hp : |p|<δ := abs_lt.mpr ⟨by unfold p; linarith [hj.1],by unfold p; linarith [hj.2]⟩
    have hpJ : |p|<δJ := lt_of_lt_of_le hp (le_trans (min_le_right _ _) (min_le_left _ _))
    have hp0 : p<0 := sub_neg.mpr hj.2
    have he : k+p=j := by unfold p; ring
    have hh := (hlocal p hp (by rwa [he])).1 ((hJ p hpJ).1 hp0)
    rwa [he] at hh
  · intro j hj hjK
    let p:=j-k
    have hp : |p|<δ := abs_lt.mpr ⟨by unfold p; linarith [hj.1],by unfold p; linarith [hj.2]⟩
    have hpJ : |p|<δJ := lt_of_lt_of_le hp (le_trans (min_le_right _ _) (min_le_left _ _))
    have hp0 : 0<p := sub_pos.mpr hj.1
    have he : k+p=j := by unfold p; ring
    have hh := (hlocal p hp (by rwa [he])).2 ((hJ p hpJ).2 hp0)
    rwa [he] at hh

end
end ViramelisIV
#print axioms ViramelisIV.positive_derivative_local_sign
#print axioms ViramelisIV.shooting_connection_oriented_crossing
