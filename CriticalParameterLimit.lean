module
public import ShootingGlobalUnique
public import DynamicsGeometry

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def shootingCriticalParameter (q c η : ℝ) : ℝ := by
  classical
  exact if h : ∃ k,criticalConnectionAt (leftThreshold q) (center q) (rootL q c) (height q) c η k
    then Classical.choose h else 0

theorem shooting_critical_parameter_spec (q c η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η) :
    criticalConnectionAt (leftThreshold q) (center q) (rootL q c) (height q) c η (shootingCriticalParameter q c η) ∧
    ∀ k,criticalConnectionAt (leftThreshold q) (center q) (rootL q c) (height q) c η k →
      k=shootingCriticalParameter q c η := by
  obtain ⟨hl1,hl2,_,_⟩ := roots_order q c hq hq1.le hc hH
  have hb : 0<center q ∧ center q<1 := by unfold center; constructor <;> linarith
  have ha : 0<leftThreshold q := by unfold leftThreshold; linarith
  have hab : 2*center q=1+leftThreshold q := by unfold center leftThreshold; ring
  obtain ⟨k,hk,huniq⟩ := shooting_critical_connection_unique (leftThreshold q) (center q) (rootL q c) (height q) c η
    hb ⟨ha,hl1⟩ hl2 hab hη (root_zero q c hH.le).1
  have hex : ∃ k,criticalConnectionAt (leftThreshold q) (center q) (rootL q c) (height q) c η k := ⟨k,hk⟩
  have hcrit : criticalConnectionAt (leftThreshold q) (center q) (rootL q c) (height q) c η (shootingCriticalParameter q c η) := by
    unfold shootingCriticalParameter
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  exact ⟨hcrit,fun j hj=>(huniq j hj).trans (huniq _ hcrit).symm⟩

theorem shooting_critical_parameter_limit_at_height (q η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hη : 0<η) :
    Tendsto (fun c=>shootingCriticalParameter q c η) (𝓝[<] (height q)) (𝓝 (shootingK0 (center q))) := by
  have hH : 0<height q := by unfold height; positivity
  have hb : 0<center q := by unfold center; linarith
  have hL : Tendsto (rootL q) (𝓝[<] (height q)) (𝓝 (center q)) := by
    have hh : Continuous (rootL q) := by unfold rootL; fun_prop
    have he : rootL q (height q)=center q := by unfold rootL; simp
    rw [←he]
    exact hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hDl : Tendsto (fun c=>shootingDl (leftThreshold q) (rootL q c)) (𝓝[<] (height q)) (𝓝 (shootingK0 (center q))) := by
    have hcL : Tendsto (fun _:ℝ=>leftThreshold q) (𝓝[<] (height q)) (𝓝 (leftThreshold q)) := tendsto_const_nhds
    have hh := (hcL.div (hL.const_mul 2) (mul_ne_zero (by norm_num) hb.ne')).const_sub 1
    have he : 1-leftThreshold q/(2*center q)=shootingK0 (center q) := by
      have hbal : 2*center q=1+leftThreshold q := by unfold center leftThreshold; ring
      unfold shootingK0
      field_simp [hb.ne']
      linarith
    rw [←he]
    exact hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hDl tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hH)] with c hc hc0
    exact (shooting_critical_parameter_spec q c η hq hq1 hc0 hc hη).1.1.1.le
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hH)] with c hc hc0
    exact (shooting_critical_parameter_spec q c η hq hq1 hc0 hc hη).1.1.2.le

end
end ViramelisIV
#print axioms ViramelisIV.shooting_critical_parameter_spec
#print axioms ViramelisIV.shooting_critical_parameter_limit_at_height
