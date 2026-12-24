module
public import ShootingGlobalUnique
public import ShootingCommonPartition

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem critical_connection_agrees_common_family
    (Z : ℝ→ℝ→ℝ×ℝ) (A N a b l H c η hi q : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hab : 2*b=1+a)
    (hη : 0<η) (hA : 0<A ∧ A<a) (hN : shootingN a hi<N ∧ N<b)
    (hhi : hi∈Ioo (shootingDl a l) (shootingK0 b))
    (hq : q∈Ioo (shootingDl a l) hi)
    (hZ : ∀ j,Z j 0=(shootingF b j a,a) ∧
        ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t)
    (hqC : criticalConnectionAt a b l H c η q) :
    shootingConnection Z a q ∧ ∀ t>0,(Z q t).2∈Ioo a (shootingN a q) := by
  have geomHi := shooting_parameter_geometry a b l hi ha hl hb.2 hab hhi
  have hlN : l<N := lt_trans geomHi.2.2.2.2.2.1 hN.1
  have hAN : A≤N := by linarith [hA.2,ha.2,hlN]
  obtain ⟨hq0,x,m,hcx,hcm,hstart,hxin,hmin,hxd,hmd,hw,hxlim,hmlim⟩ := hqC
  have geom := shooting_parameter_geometry a b l q ha hl hb.2 hab hq0
  have hqn : shootingN a q<N := lt_trans (shootingN_strictMono a ha.1 (show q∈Iio 1 from geom.2.2.2.1)
    (show hi∈Iio 1 from geomHi.2.2.2.1) hq.2) hN.1
  let Zp:=fun p=>Z (q+p)
  have hZp : ∀ p,Zp p 0=(shootingF b (q+1*p) a,a) ∧
      ∀ t,HasDerivAt (Zp p) (paramShooting b H c q η 1 0 (p,clampRect A N (Zp p t))) t := by
    intro p
    simpa [Zp,paramShooting,clippedShootingField,Function.comp_apply] using hZ (q+p)
  have hbase (t : ℝ) (ht : 0≤t) : Z q t=(x t,m t) := by
    have hstate (u : ℝ) (hu : u∈Icc 0 t) : (x u,m u)∈Icc (0:ℝ) 1 ×ˢ Icc A N := by
      refine ⟨⟨(hxin u hu.1).1.le,(hxin u hu.1).2.le⟩,?_⟩
      rcases eq_or_lt_of_le hu.1 with h|h
      · rw [←h,hstart.1]
        exact ⟨hA.2.le,le_trans (lt_trans ha.2 hlN).le le_rfl⟩
      · exact ⟨le_trans hA.2.le (hmin u h).1.le,le_trans (hmin u h).2.le hqn.le⟩
    have hh := clipped_shooting_family_base_matches Zp x m a b H c q η 1 0 A N t hb hη hA.1 hAN hN.2 ht hZp
      ⟨hstart.2,hstart.1⟩ hstate (fun u hu=>hxd u hu.1) (fun u hu=>hmd u hu.1) t ⟨ht,le_rfl⟩
    simpa [Zp] using hh
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply hxlim.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [hbase t ht]
  · apply hmlim.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [hbase t ht]
  · intro t ht
    rw [hbase t ht.le]
    exact hmin t ht

theorem critical_connection_global_outcomes (a b l H c η k j : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hab : 2*b=1+a)
    (hη : 0<η) (hf : activeF b H c l=0)
    (hk : criticalConnectionAt a b l H c η k) (hj : j∈Ioo (shootingDl a l) (shootingK0 b)) :
    ∃ (hi A N : ℝ) (Z : ℝ→ℝ→ℝ×ℝ),
      j<hi ∧ k<hi ∧ hi∈Ioo (shootingDl a l) (shootingK0 b) ∧ 0<A ∧ A<a ∧ shootingN a hi<N ∧ N<b ∧
      (∀ q,Z q 0=(shootingF b q a,a) ∧
        ∀ t,HasDerivAt (Z q) (clippedShootingField A N b H c q η (Z q t)) t) ∧
      (j<k → j∈robustEscape (fun q t=>(Z q t).2) (shootingN a) a) ∧
      (k<j → j∈robustReturn (fun q t=>(Z q t).2) (shootingN a) a) := by
  obtain ⟨hi,hij,hik⟩ := exists_between (max_lt hj.2 hk.1.2)
  have hjhi : j<hi := lt_of_le_of_lt (le_max_left _ _) hij
  have hkhi : k<hi := lt_of_le_of_lt (le_max_right _ _) hij
  have hhi : hi∈Ioo (shootingDl a l) (shootingK0 b) := ⟨lt_trans hk.1.1 hkhi,hik⟩
  have geomHi := shooting_parameter_geometry a b l hi ha hl hb.2 hab hhi
  let A:=a/2
  let N:=(shootingN a hi+b)/2
  have hA : 0<A ∧ A<a := ⟨by unfold A; linarith [ha.1],by unfold A; linarith [ha.1]⟩
  have hN : shootingN a hi<N ∧ N<b := by unfold N; constructor <;> linarith [geomHi.2.2.2.2.2.2.1]
  have hlN : l<N := lt_trans geomHi.2.2.2.2.2.1 hN.1
  have hAN : A≤N := by linarith [hA.2,ha.2,hlN]
  obtain ⟨Z,hZ⟩ := clipped_shooting_family_exists A N b H c η a hb hA.1 hAN hN.2 hη
  have hK := critical_connection_agrees_common_family Z A N a b l H c η hi k hb ha hl hab hη hA hN hhi ⟨hk.1.1,hkhi⟩ hZ hk
  obtain ⟨hleft,hright⟩ := shooting_common_family_outcome_partition Z A N a b l H c η hi hb hA ha ⟨hlN,hN.2⟩ hab hη hf hhi hN.1 hZ
    k ⟨hk.1.1,hkhi⟩ hK
  exact ⟨hi,A,N,Z,hjhi,hkhi,hhi,hA.1,hA.2,hN.1,hN.2,hZ,fun h=>hleft j ⟨hj.1,h⟩,fun h=>hright j ⟨h,hjhi⟩⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_connection_agrees_common_family
#print axioms ViramelisIV.critical_connection_global_outcomes
