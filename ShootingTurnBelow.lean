module
public import CriticalShootingReturn

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem shooting_turn_below_wall (x m : ℝ→ℝ) (T a b l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b)
    (hη : 0<η) (hk : k<shootingK0 b) (hf : activeF b H c l=0)
    (hFa : 0<shootingF b k a) (hFl : shootingF b k l<1)
    (hT : 0<T) (hstart : m 0=a ∧ x 0=shootingF b k a)
    (hstate : ∀ t∈Icc 0 T,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<b))
    (hxd : ∀ t∈Icc 0 T,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t∈Icc 0 T,HasDerivAt m (shootingW b k x m t) t)
    (hturn : shootingW b k x m T=0 ∧ m T≤l) : m T<a := by
  let V:=fun t=>activeEnergy b l (shootingF b k l) η (x t) (m t)
  let V':=fun t=>(shootingF b k (m t)-shootingF b k l)*shootingG b H c η (m t)
  have hl' : 0<l ∧ l<b := ⟨lt_trans ha.1 ha.2,hl⟩
  have hV : ∀ t∈Icc 0 T,HasDerivAt V (V' t) t := fun t ht=>
    shooting_energy_derivative_rescaled x m t b H c k η l hb hη hf (hstate t ht).1 (hstate t ht).2 (hxd t ht) (hmd t ht)
  have hVp : 0<V' 0 := shooting_energy_increasing b H c k η (x 0) (m 0) l hb.1.ne'
    (hstate 0 ⟨le_rfl,hT.le⟩).2 hl' hη (lt_trans (hstate 0 ⟨le_rfl,hT.le⟩).2.2 hb.2) hk hf (by rw [hstart.1]; exact ha.2.ne)
  obtain ⟨u,hu,hu'⟩ := positive_derivative_right_of_zero (fun t=>V t-V 0) 0 T (V' 0) hT hVp
    ((hV 0 ⟨le_rfl,hT.le⟩).sub_const (V 0)) (by simp)
  have hmono : V u≤V T := by
    apply neg_le_neg_iff.mp
    apply derivative_nonpositive_endpoint (fun t=>-V t) (fun t=>-V' t) u T hu.2
    · exact fun t ht=>(hV t ⟨le_trans hu.1.le ht.1,ht.2⟩).continuousAt.neg.continuousWithinAt
    · exact fun t ht=>(hV t ⟨le_trans hu.1.le ht.1.le,ht.2.le⟩).neg
    · intro t ht
      have hh := (hstate t ⟨le_trans hu.1.le ht.1.le,ht.2.le⟩).2
      by_cases he : m t=l
      · simp [V',he]
      · exact neg_nonpos.mpr (shooting_energy_increasing b H c k η (x t) (m t) l hb.1.ne' hh hl' hη (lt_trans hh.2 hb.2) hk hf he).le
  have hstrict : V 0<V T := by linarith
  have hXT : x T=shootingF b k (m T) := by have hh:=hturn.1; unfold shootingW at hh; linarith
  unfold V at hstrict
  rw [hstart.1,hstart.2,hXT] at hstrict
  by_contra hn
  push Not at hn
  rcases eq_or_lt_of_le hn with he|he
  · rw [←he] at hstrict
    exact (lt_irrefl _ hstrict)
  · have hh := shooting_nullcline_energy_decreases b H c k η a l (m T) hb hη hk ⟨ha.1,he⟩ hturn.2 hl hf hFa hFl
    linarith

end
end ViramelisIV
#print axioms ViramelisIV.shooting_turn_below_wall
