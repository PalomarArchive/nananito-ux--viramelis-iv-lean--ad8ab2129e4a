module
public import DirectionalHighParameter
public import ShootingOrientedCrossing

@[expose] public section


open Set Filter Metric MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 3000000

theorem directional_critical_side_from_sensitivity
    (ell K x m E : ℝ→ℝ) (a b l H c k η κ χ Ik Ic R : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<shootingN a k ∧ shootingN a k<b)
    (hab : 2*b=1+a) (hk : k∈Ioo (shootingDl a l) (shootingK0 b)) (hk1 : k<1)
    (hη : 0<η) (hf : activeF b H c l=0)
    (hell : ContinuousAt ell 0) (hell0 : ell 0=l)
    (hR : 0<R)
    (hcrit : ∀ p,|p|<R → criticalConnectionAt a b (ell p) H (c+χ*p) η (K p))
    (hroot : ∀ p,|p|<R → activeF b H (c+χ*p) (ell p)=0)
    (hcx : Continuous x) (hcm : Continuous m)
    (hstart : x 0=shootingF b k a ∧ m 0=a)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a (shootingN a k))
    (hinside : ∀ t>0,m t∈Ioo a (shootingN a k))
    (hxd : ∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (shootingW b k x m t) t)
    (hw : ∀ t>0,0<shootingW b k x m t)
    (hxlim : Tendsto x atTop (𝓝 1)) (hmlim : Tendsto m atTop (𝓝 (shootingN a k)))
    (hEpos : ∀ t,0<E t)
    (hEd : ∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t)
    (hElim : Tendsto E atTop (𝓝 0))
    (hIf : ∀ t≥0,IntervalIntegrable (fun u=>E u*shootingH b (m u)*shootingG b H c η (m u)) volume 0 t)
    (hIg : ∀ t≥0,IntervalIntegrable (fun u=>E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) volume 0 t)
    (hIk : Tendsto (fun t=>∫ u in 0..t,E u*shootingH b (m u)*shootingG b H c η (m u)) atTop (𝓝 Ik))
    (hIc : Tendsto (fun t=>∫ u in 0..t,E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) atTop (𝓝 Ic)) :
    ∃ δ>0,∀ p,|p|<δ →
      (0<(κ*Ik-χ*Ic)*p → K p<k+κ*p) ∧ ((κ*Ik-χ*Ic)*p<0 → k+κ*p<K p) := by
  obtain ⟨S,A,N,ε,ρ,r,C,Z,Y,hS,hA,hAa,hnN,hNb,hε,hε1,hρ,hC,hr,hr0,hYb,hY,hdep,huS,huTiny,hZ,hbase,hgS,hJ0,hJd⟩ :=
    shooting_connection_separation_sensitivity_rich x m E a b l H c k η κ χ Ik Ic hb ha hl hab hk.2 hk1 hη hf
      hcx hcm hstart hstate hxd hmd hw hxlim hmlim hEpos hEd hElim hIf hIg hIk hIc
  let n:=shootingN a k
  let y0:=1/(shootingSlope b k n+shootingG b H c η n)
  let L:=y0-r
  let U:=y0+r
  have hL : 0<L := by unfold L; linarith
  have hU : L≤U := by unfold L U; linarith
  obtain ⟨hi,hki,hiK,hiN,δh,hδh,hhi⟩ := directional_perturbed_hi ell a b l k κ N ha ⟨hl.1,hnN,hNb⟩ hk hk1 hell hell0
  have hroot' : ∃ R>0,∀ p,|p|<R → activeF b H (c+χ*p) (ell p)=0 := ⟨R,hR,hroot⟩
  obtain ⟨hd,δG,hδG,hG⟩ := directional_perturbed_graph_valid Y ell a b l H c k η κ χ ε ρ L U hb ⟨lt_trans ha.1 ha.2,hl⟩ hab hk1 hη
    hell hell0 hroot' ⟨hε,hε1⟩ hρ hL hU hYb hY
  let d:=min ε ((n-l)/(2*U))
  have huD : 1-x S<d := by
    unfold d
    apply lt_min huS
    have hU0 : 0<U := lt_of_lt_of_le hL hU
    have hh := (lt_div_iff₀ (show 0<4*U by positivity)).mp huTiny
    apply (lt_div_iff₀ (show 0<2*U by positivity)).mpr
    nlinarith only [hh,mul_nonneg (sub_nonneg.mpr (hstate S hS.le).1.2.le) hU0.le,sub_pos.mpr hl.1]
  have hmS : l<m S := by
    have hm := (hstate S hS.le).2
    exact (shooting_g_sign b H c η (m S) l hb hη ⟨lt_of_lt_of_le ha.1 hm.1,lt_of_le_of_lt hm.2 hl.2⟩
      ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩ hf).2.1.mp hgS
  have hFa : 0<shootingF b k a ∧ shootingF b k a<1 := by rw [←hstart.1]; exact (hstate 0 le_rfl).1
  obtain ⟨δI,hδI,hI⟩ := directional_connection_nearby_inside_until Z ell A N a b l H c η k κ χ S C hb ⟨hA,hAa⟩ ha ⟨hl.1,hnN,hNb⟩
    hη hk1 hS hell hell0 hroot' hC hdep hFa hZ
    (fun t ht=>by rw [hbase t ⟨ht.1.le,ht.2⟩]; exact hinside t ht.1)
  let J:=fun p=>shootingN a (k+κ*p)-(1-(Z p S).1)*Y p (Real.log ((1-(Z p S).1)/ε))-(Z p S).2
  have hJ0' : J 0=0 := hJ0
  have hJd' : HasDerivAt J ((κ*Ik-χ*Ic)/(E S*shootingG b H c η (m S))) 0 := hJd
  let v:=κ*Ik-χ*Ic
  have hsign : ∃ δ>0,∀ p,|p|<δ → (0<v*p → 0<J p) ∧ (v*p<0 → J p<0) := by
    rcases lt_trichotomy v 0 with hv|hv|hv
    · have hJneg : HasDerivAt (fun p=>-J p) (-(v/(E S*shootingG b H c η (m S)))) 0 := hJd'.neg
      obtain ⟨δ,hδ,hh⟩ := positive_derivative_local_sign (fun p=>-J p) _
        (neg_pos.mpr (div_neg_of_neg_of_pos hv (mul_pos (hEpos S) hgS))) (by rw [hJ0']; simp) hJneg
      refine ⟨δ,hδ,?_⟩
      intro p hp
      constructor
      · intro h
        have hp' : p<0 := (mul_pos_iff.mp h).resolve_left (by intro h'; linarith [h'.1]) |>.2
        linarith [(hh p hp).1 hp']
      · intro h
        have hp' : 0<p := (mul_neg_iff.mp h).resolve_left (by intro h'; linarith [h'.1]) |>.2
        linarith [(hh p hp).2 hp']
    · exact ⟨1,by norm_num,fun p _=>by rw [hv,zero_mul]; simp⟩
    · obtain ⟨δ,hδ,hh⟩ := positive_derivative_local_sign J _ (div_pos hv (mul_pos (hEpos S) hgS)) hJ0' hJd'
      refine ⟨δ,hδ,?_⟩
      intro p hp
      constructor
      · intro h
        exact (hh p hp).2 ((mul_pos_iff.mp h).resolve_right (by intro h'; linarith [h'.1]) |>.2)
      · intro h
        exact (hh p hp).1 ((mul_neg_iff.mp h).resolve_right (by intro h'; linarith [h'.1]) |>.2)
  obtain ⟨δJ,hδJ,hJ⟩ := hsign
  let e:=min ((m S-l)/2) (d-(1-x S))
  have he : 0<e := lt_min (div_pos (sub_pos.mpr hmS) (by norm_num)) (sub_pos.mpr huD)
  have heEll : ∀ᶠ p in 𝓝 0,ell p<l+e := hell.eventually_lt continuousAt_const (by rw [hell0]; linarith)
  obtain ⟨δe,hδe,hEllB⟩ := Metric.eventually_nhds_iff.mp heEll
  let δ:=min (min (min δG δI) (min δJ δh)) (min (min R δe) (e/(C+1)))
  have hδ : 0<δ := lt_min (lt_min (lt_min hδG hδI) (lt_min hδJ hδh)) (lt_min (lt_min hR hδe) (div_pos he (by linarith)))
  refine ⟨δ,hδ,?_⟩
  intro p hp
  have hpG : |p|<δG := lt_of_lt_of_le hp (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hpI : |p|<δI := lt_of_lt_of_le hp (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hpJ : |p|<δJ := lt_of_lt_of_le hp (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hph : |p|<δh := lt_of_lt_of_le hp (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hpR : |p|<R := lt_of_lt_of_le hp (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hpe : |p|<δe := lt_of_lt_of_le hp (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hpC : C*|p|<e := by
    have hh := (lt_div_iff₀ (show 0<C+1 by linarith)).mp (lt_of_lt_of_le hp (le_trans (min_le_right _ _) (min_le_right _ _)))
    nlinarith only [hh,abs_nonneg p]
  have hEll' := hEllB (by rw [Real.dist_eq,sub_zero]; exact hpe)
  have hh := hdep p S ⟨hS.le,le_rfl⟩
  rw [hbase S ⟨hS.le,le_rfl⟩,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at hh
  have hm' : ell p<(Z p S).2 := by linarith [(abs_le.mp hh.2).1,show e≤(m S-l)/2 from min_le_left _ _]
  have hu' : 1-(Z p S).1<d := by linarith [(abs_le.mp hh.1).1,show e≤d-(1-x S) from min_le_right _ _]
  obtain ⟨hlim,hgraph⟩ := hG p hpG
  let G:=fun u=>shootingN a (k+κ*p)-u*Y p (Real.log (u/ε))
  obtain ⟨ha',hl',hhi',hkp⟩ := hhi p hph
  have hAN : A≤N := by linarith [hAa,ha',hl']
  obtain ⟨W,hW⟩ := clipped_shooting_family_exists A N b H (c+χ*p) η a hb hA hAN hNb hη
  have hZp : ∀ t,HasDerivAt (Z p) (clippedShootingField A N b H (c+χ*p) (k+κ*p) η (Z p t)) t := by
    intro t
    simpa [paramShooting,clippedShootingField,Function.comp_apply] using (hZ p).2 t
  have hmatch := identical_clipped_paths (Z p) (W (k+κ*p)) A N b H (c+χ*p) (k+κ*p) η hb hA hAN hNb hη
    ((hZ p).1.trans (hW (k+κ*p)).1.symm) hZp (hW (k+κ*p)).2
  have hI' : ∀ t∈Ioc 0 S,(W (k+κ*p) t).2∈Ioo a (shootingN a (k+κ*p)) := by
    intro t ht
    rw [←hmatch t ht.1.le]
    exact hI p hpI t ht
  have hEq := hmatch S hS.le
  have hc' := clipped_section_outcome W G A N a b (ell p) H (c+χ*p) η hi (k+κ*p) S d hb ⟨hA,hAa⟩
    ⟨ha.1,ha'⟩ ⟨hl',hNb⟩ hab hη (hroot p hpR) hhi' hiN hkp hW hS hI'
    (by rw [←hEq]; exact hm') (by rw [←hEq]; exact hu') hlim hgraph
  have horder := clipped_family_exit_side_order W A N a b (ell p) H (c+χ*p) η hi (K p) (k+κ*p) hb ⟨hA,hAa⟩
    ⟨ha.1,ha'⟩ ⟨hl',hNb⟩ hab hη (hroot p hpR) hhi' hiN hkp (hcrit p hpR) hW
  constructor
  · intro h
    have hj := (hJ p hpJ).1 h
    apply horder.2 (hc'.2 ?_)
    rw [←hEq]
    unfold J at hj
    unfold G
    linarith
  · intro h
    have hj := (hJ p hpJ).2 h
    apply horder.1 (hc'.1 ?_)
    rw [←hEq]
    unfold J at hj
    unfold G
    linarith

end
end ViramelisIV
#print axioms ViramelisIV.directional_critical_side_from_sensitivity