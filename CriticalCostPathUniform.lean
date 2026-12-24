module
public import CriticalCostContinuousPrep

@[expose] public section


open Set Filter Metric MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

def criticalCostPath (q c η : ℝ) (x m : ℝ→ℝ) : Prop :=
  let a:=leftThreshold q
  let b:=center q
  let H:=height q
  let k:=shootingCriticalParameter q c η
  (m 0=a ∧ x 0=shootingF b k a) ∧
  (∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a (shootingN a k)) ∧
  (∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t) ∧
  (∀ t≥0,HasDerivAt m (shootingW b k x m t) t)

theorem critical_cost_path_matches_clipped (q c η A N T : ℝ) (x m : ℝ→ℝ)
    (Z : ℝ→ℝ→ℝ×ℝ) (hq : 1/2<q) (hq1 : q<1) (hη : 0<η)
    (hA : 0<A ∧ A≤leftThreshold q) (hAN : A≤N) (hNb : N<center q)
    (hnN : shootingN (leftThreshold q) (shootingCriticalParameter q c η)≤N)
    (hT : 0≤T) (hpath : criticalCostPath q c η x m)
    (hZ : ∀ j,Z j 0=(shootingF (center q) j (leftThreshold q),leftThreshold q) ∧
      ∀ t,HasDerivAt (Z j) (clippedShootingField A N (center q) (height q) c j η (Z j t)) t) :
    ∀ t∈Icc 0 T,Z (shootingCriticalParameter q c η) t=(x t,m t) := by
  let a:=leftThreshold q
  let b:=center q
  let H:=height q
  let k:=shootingCriticalParameter q c η
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  let Zp:=fun p=>Z (k+p)
  have hZp : ∀ p,Zp p 0=(shootingF b (k+1*p) a,a) ∧
      ∀ t,HasDerivAt (Zp p) (paramShooting b H c k η 1 0 (p,clampRect A N (Zp p t))) t := by
    intro p
    simpa [Zp,paramShooting,clippedShootingField,Function.comp_apply,a,b,H] using hZ (k+p)
  obtain ⟨hstart,hstate,hxd,hmd⟩ := hpath
  have hstate' (t : ℝ) (ht : t∈Icc 0 T) : (x t,m t)∈Icc (0:ℝ) 1 ×ˢ Icc A N :=
    ⟨⟨(hstate t ht.1).1.1.le,(hstate t ht.1).1.2.le⟩,⟨le_trans hA.2 (hstate t ht.1).2.1,le_trans (hstate t ht.1).2.2 hnN⟩⟩
  have hmatch := clipped_shooting_family_base_matches Zp x m a b H c k η 1 0 A N T hb hη hA.1 hAN hNb hT hZp
    ⟨hstart.2,hstart.1⟩ hstate' (fun t ht=>hxd t ht.1) (fun t ht=>hmd t ht.1)
  simpa only [Zp,add_zero,k] using hmatch

theorem critical_cost_path_uniform (x m : ℝ→ℝ→ℝ) (q c η T : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η) (hT : 0≤T)
    (hpath : ∀ z∈Ioo 0 (height q),criticalCostPath q z η (x z) (m z)) :
    ∀ ε>0,∃ δ>0,∀ z,|z-c|<δ → ∀ t∈Icc 0 T,
      dist (x z t,m z t) (x c t,m c t)<ε := by
  let a:=leftThreshold q
  let b:=center q
  let H:=height q
  let k:=fun z=>shootingCriticalParameter q z η
  have ha : 0<a := by unfold a leftThreshold; linarith
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  obtain ⟨hl1,hl2,_,_⟩ := roots_order q c hq hq1.le hc hH
  have hab : a<b := lt_trans hl1 hl2
  have hab2 : 2*b=1+a := by unfold a b center leftThreshold; ring
  have hk := (shooting_critical_parameter_spec q c η hq hq1 hc hH hη).1.1
  have geom := shooting_parameter_geometry a b (rootL q c) (k c) ⟨ha,hl1⟩ hl2 hb.2 hab2 hk
  let N:=(shootingN a (k c)+b)/2
  let A:=a/2
  have hA : 0<A ∧ A≤a := by unfold A; constructor <;> linarith
  have hnN : shootingN a (k c)<N := by unfold N; linarith [geom.2.2.2.2.2.2.1]
  have hNb : N<b := by unfold N; linarith [geom.2.2.2.2.2.2.1]
  have hAN : A≤N := by linarith [hA.2,hl1,geom.2.2.2.2.2.1,hnN]
  obtain ⟨D,hD,hbound⟩ := clipped_shooting_two_parameter_bound a b H c (k c) η A N T hb hη hA.1 hAN hNb ha hab hT
  obtain ⟨Z,hZ⟩ := clipped_shooting_family_exists A N b H c η a hb hA.1 hAN hNb hη
  have hmatch := critical_cost_path_matches_clipped q c η A N T (x c) (m c) Z hq hq1 hη hA hAN hNb hnN.le hT (hpath c ⟨hc,hH⟩) hZ
  obtain ⟨d,hd,hder⟩ := article_critical_cost_positive q c η hq hq1 hc hH hη
  have hkC : ContinuousAt k c := hder.continuousAt
  have hnC : ContinuousAt (fun z=>shootingN a (k z)) c :=
    ((shootingN_continuous_below_one a (k c) geom.2.2.2.1).continuousAt (Iio_mem_nhds geom.2.2.2.1)).comp hkC
  have hnE : ∀ᶠ z in 𝓝 c,shootingN a (k z)<N := hnC.eventually_lt continuousAt_const hnN
  have hzE : ∀ᶠ z in 𝓝 c,z∈Ioo 0 H := Ioo_mem_nhds hc hH
  have hdC : ContinuousAt (fun z=>D*(|k z-k c|+|z-c|)) c := continuousAt_const.mul ((hkC.sub continuousAt_const).abs.add (continuousAt_id.sub continuousAt_const).abs)
  intro ε hε
  have hde : ∀ᶠ z in 𝓝 c,D*(|k z-k c|+|z-c|)<ε := hdC.eventually_lt continuousAt_const (by simpa using hε)
  obtain ⟨δ,hδ,hδB⟩ := Metric.eventually_nhds_iff.mp (hnE.and (hzE.and hde))
  refine ⟨δ,hδ,?_⟩
  intro z hz t ht
  obtain ⟨hN,hz',hbound'⟩ := hδB (by simpa only [Real.dist_eq] using hz)
  obtain ⟨W,hW⟩ := clipped_shooting_family_exists A N b H z η a hb hA.1 hAN hNb hη
  have hwmatch := critical_cost_path_matches_clipped q z η A N T (x z) (m z) W hq hq1 hη hA hAN hNb hN.le hT (hpath z hz') hW
  have hh := hbound z (k z) (Z (k c)) (W (k z)) (hZ (k c)).1 (hW (k z)).1 (hZ (k c)).2 (hW (k z)).2 t ht
  rw [hmatch t ht,hwmatch t ht] at hh
  exact lt_of_le_of_lt hh hbound'

end
end ViramelisIV
#print axioms ViramelisIV.critical_cost_path_matches_clipped
#print axioms ViramelisIV.critical_cost_path_uniform