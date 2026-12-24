module
public import CriticalGivenPhysical
public import ACWallToReference
public import ACCriticalRegular

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem article_critical_right_connection (q c η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η) :
    let a:=leftThreshold q
    let b:=center q
    let k:=shootingCriticalParameter q c η
    ∃ (Y N C : ℝ→ℝ),interiorFilippovAfter a b c k η 0 Y N C ∧
      Y 0=(1/2-k*a)/(b-a) ∧ N 0=a ∧
      Tendsto Y atTop (𝓝 1) ∧ Tendsto N atTop (𝓝 (shootingN a k)) := by
  dsimp only
  let a:=leftThreshold q
  let b:=center q
  let l:=rootL q c
  let H:=height q
  let k:=shootingCriticalParameter q c η
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have ha0 : 0<a := by unfold a leftThreshold; linarith
  obtain ⟨hal,hlb,_,_⟩:=roots_order q c hq hq1.le hc hH
  have hab : a<b := lt_trans hal hlb
  have hab2 : 2*b=1+a := by unfold a b leftThreshold center; ring
  have hH' : H=(1-b)^2/2 := by unfold H b height center; ring
  have hcrit := (shooting_critical_parameter_spec q c η hq hq1 hc hH hη).1
  obtain ⟨Y,N,hcy,hcn,hstart,hxin,hmin,hyd,hnd,hxlim,hmlim⟩:=
    critical_connection_given_in_physical_time a b l H c η k hb ⟨ha0,hal⟩ hlb hab2 hη hcrit
  have hnb := (shooting_parameter_geometry a b l k ⟨ha0,hal⟩ hlb hb.2 hab2 hcrit.1).2.2.2.2.2.2.1
  have hstate : ∀ t≥0,(0<Y t ∧ Y t<1) ∧ (0<N t ∧ N t<1) ∧ a≤N t := by
    intro t ht
    rcases eq_or_lt_of_le ht with he|hl
    · rw [←he,hstart.1]
      exact ⟨hxin 0 le_rfl,⟨ha0,lt_trans hab hb.2⟩,le_rfl⟩
    · have hh:=hmin t hl
      exact ⟨hxin t ht,⟨lt_trans ha0 hh.1,lt_trans (lt_trans hh.2 hnb) hb.2⟩,hh.1.le⟩
  have href := active_above_wall_is_right a b H c k η 0 Y N hab hab2 hH' hcy hcn hstate hyd hnd
  exact ⟨Y,N,fun t=>activeB b k (Y t) (N t),href,hstart.2.trans (shootingF_at_tangent a b k hb.1 hab),hstart.1,hxlim,hmlim⟩

theorem ac_critical_wall_to_saddle (q c η s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c (shootingCriticalParameter q c η) η s x m B)
    (hm : m s=leftThreshold q)
    (hx : (1/2-shootingCriticalParameter q c η*leftThreshold q)/(center q-leftThreshold q)≤x s) :
    Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN (leftThreshold q) (shootingCriticalParameter q c η))) := by
  let a:=leftThreshold q
  let b:=center q
  let k:=shootingCriticalParameter q c η
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have ha : 0<a ∧ a<1 := by unfold a leftThreshold; constructor <;> linarith
  have hab : a<b := by unfold a b center leftThreshold; linarith
  have hk := (shooting_critical_parameter_spec q c η hq hq1 hc hH hη).1.1.2
  have hI : 0 < inactiveB k a := by
    have hh := (lt_div_iff₀ (show 0<2*b by linarith [hb.1])).mp hk
    have hk0 := (shooting_parameter_geometry a b (rootL q c) k
      ⟨ha.1,(roots_order q c hq hq1.le hc hH).1⟩ (roots_order q c hq hq1.le hc hH).2.1 hb.2
      (by unfold a b center leftThreshold; ring) (shooting_critical_parameter_spec q c η hq hq1 hc hH hη).1.1).2.2.1
    unfold inactiveB
    nlinarith [mul_pos (show 0<k by linarith) (sub_pos.mpr hab)]
  obtain ⟨Y,N,C,href,hY,hN,hxlim,hmlim⟩:=article_critical_right_connection q c η hq hq1 hc hH hη
  obtain ⟨T,hT,hmT,hxT,hmatch⟩:=ac_wall_to_right_reference a b c k η s Y N C x m B ha hab hb hη hc hI href hY hN hsol hm hx
  have hs : Tendsto (fun t:ℝ=>t-T) atTop atTop := by
    apply tendsto_atTop.mpr
    intro z
    filter_upwards [eventually_ge_atTop (z+T)] with t ht
    linarith
  exact ⟨(hxlim.comp hs).congr' (by filter_upwards [eventually_ge_atTop T] with t ht; exact (hmatch t ht).1.symm),
    (hmlim.comp hs).congr' (by filter_upwards [eventually_ge_atTop T] with t ht; exact (hmatch t ht).2.symm)⟩

end
end ViramelisIV
#print axioms ViramelisIV.article_critical_right_connection
#print axioms ViramelisIV.ac_critical_wall_to_saddle
