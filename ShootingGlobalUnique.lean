module
public import ShootingCommonUnique
public import ShootingConnectionExistence

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def criticalConnectionAt (a b l H c η k : ℝ) : Prop :=
  k∈Ioo (shootingDl a l) (shootingK0 b) ∧ ∃ x m : ℝ→ℝ,
    Continuous x ∧ Continuous m ∧
    (m 0=a ∧ x 0=shootingF b k a) ∧
    (∀ t≥0,0<x t ∧ x t<1) ∧
    (∀ t>0,m t∈Ioo a (shootingN a k)) ∧
    (∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t) ∧
    (∀ t≥0,HasDerivAt m (shootingW b k x m t) t) ∧
    (∀ t>0,0<shootingW b k x m t) ∧
    Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN a k))

theorem shooting_critical_connection_unique (a b l H c η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hab : 2*b=1+a)
    (hη : 0<η) (hf : activeF b H c l=0) :
    ∃! k,criticalConnectionAt a b l H c η k := by
  obtain ⟨k,hk,hcon⟩ := shooting_connection_exists a b l H c η hb ha hl hab hη hf
  have hcrit : criticalConnectionAt a b l H c η k := ⟨hk,hcon⟩
  refine ⟨k,hcrit,?_⟩
  intro j hj
  obtain ⟨hi,hij,hik⟩ := exists_between (max_lt hj.1.2 hk.2)
  have hjhi : j<hi := lt_of_le_of_lt (le_max_left _ _) hij
  have hkhi : k<hi := lt_of_le_of_lt (le_max_right _ _) hij
  have hhi : hi∈Ioo (shootingDl a l) (shootingK0 b) := ⟨lt_trans hk.1 hkhi,hik⟩
  have geomHi := shooting_parameter_geometry a b l hi ha hl hb.2 hab hhi
  have hnHi : l<shootingN a hi ∧ shootingN a hi<b := ⟨geomHi.2.2.2.2.2.1,geomHi.2.2.2.2.2.2.1⟩
  let A:=a/2
  let N:=(shootingN a hi+b)/2
  have hA : 0<A ∧ A<a := ⟨by unfold A; linarith [ha.1],by unfold A; linarith [ha.1]⟩
  have hN : shootingN a hi<N ∧ N<b := by unfold N; constructor <;> linarith [hnHi.2]
  have hlN : l<N := lt_trans hnHi.1 hN.1
  have hAN : A≤N := by linarith [hA.2,ha.2,hlN]
  obtain ⟨Z,hZ⟩ := clipped_shooting_family_exists A N b H c η a hb hA.1 hAN hN.2 hη
  have hmatch (q : ℝ) (hq : q∈Ioo (shootingDl a l) hi)
      (hqC : criticalConnectionAt a b l H c η q) :
      shootingConnection Z a q ∧ ∀ t>0,(Z q t).2∈Ioo a (shootingN a q) := by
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
  exact shooting_common_family_connection_unique Z A N a b l H c η hi hb hA ha ⟨hlN,hN.2⟩ hab hη hf hhi hN.1 hZ
    j ⟨hj.1.1,hjhi⟩ k ⟨hk.1,hkhi⟩ (hmatch j ⟨hj.1.1,hjhi⟩ hj) (hmatch k ⟨hk.1,hkhi⟩ hcrit)

end
end ViramelisIV
#print axioms ViramelisIV.shooting_critical_connection_unique
