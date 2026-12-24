module
public import ShootingTimeChangeContinuous
public import ShootingGlobalUnique

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem critical_connection_given_in_physical_time (a b l H c η k : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hab : 2*b=1+a)
    (hη : 0<η) (hcrit : criticalConnectionAt a b l H c η k) :
    ∃ x m : ℝ→ℝ, Continuous x ∧ Continuous m ∧
      (m 0=a ∧ x 0=shootingF b k a) ∧
      (∀ t≥0,0<x t ∧ x t<1) ∧
      (∀ t>0,m t∈Ioo a (shootingN a k)) ∧
      (∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t) ∧
      Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN a k)) := by
  obtain ⟨hk,x,m,hcx,hcm,hstart,hxin,hmin,hxd,hmd,_,hxlim,hmlim⟩ := hcrit
  let n:=shootingN a k
  have geom := shooting_parameter_geometry a b l k ha hl hb.2 hab hk
  have hln : l<n := geom.2.2.2.2.2.1
  have hnb : n<b := geom.2.2.2.2.2.2.1
  have hFn : shootingF b k n=1 := geom.2.2.2.2.2.2.2.1
  have hFa : 0<shootingF b k a := lt_trans (by linarith [geom.1]) geom.2.2.2.2.2.2.2.2.1
  have hstate : ∀ t≥0,m t∈Icc a n := by
    intro t ht
    rcases eq_or_lt_of_le ht with h|h
    · rw [←h,hstart.1]; exact ⟨le_rfl,(lt_trans ha.2 hln).le⟩
    · exact Ioo_subset_Icc_self (hmin t h)
  have hF := shooting_F_strictMono b k hb.1 hk.2
  have hW : ∀ t≥0,|shootingW b k x m t|≤1 := by
    intro t ht
    have hh := hstate t ht
    have hm : m t∈Ioo 0 b := ⟨lt_of_lt_of_le ha.1 hh.1,lt_of_le_of_lt hh.2 hnb⟩
    have hF0:=hF.monotoneOn ⟨ha.1,lt_trans ha.2 hl⟩ hm hh.1
    have hF1:=hF.monotoneOn hm ⟨by linarith [ha.1,ha.2,hln],hnb⟩ hh.2
    rw [hFn] at hF1
    have hx := hxin t ht
    rw [shootingW,abs_le]
    constructor <;> linarith [hx.1,hx.2]
  obtain ⟨τ,hτc,hτ0,hτnon,hτlim,hτd⟩ := shooting_time_change_continuous m a n b η ha.1 (lt_trans ha.2 hln).le hnb hb.2 hη hstate hcm
    (fun t ht=>⟨shootingW b k x m t,hW t ht,hmd t ht⟩)
  have hτpos : ∀ t>0,0<τ t := by
    intro t ht
    have hτc : ContinuousOn τ (Icc 0 t) := fun z hz=>(hτd z hz.1).continuousAt.continuousWithinAt
    have hh := derivative_positive_endpoint τ (fun z=>η*M (m (τ z))*(b-m (τ z))) 0 t ht hτc
      (fun z hz=>hτd z hz.1.le)
      (fun z hz=>by
        have h := hstate (τ z) (hτnon z hz.1.le)
        unfold M
        exact mul_pos (mul_pos hη (mul_pos (lt_of_lt_of_le ha.1 h.1) (by linarith [h.2,hnb,hb.2]))) (by linarith [h.2,hnb]))
    simpa only [hτ0] using hh
  let Xp:=x∘τ
  let Mp:=m∘τ
  refine ⟨Xp,Mp,hcx.comp hτc,hcm.comp hτc,⟨by change m (τ 0)=a; rw [hτ0,hstart.1],by change x (τ 0)=shootingF b k a; rw [hτ0,hstart.2]⟩,
    (fun t ht=>hxin (τ t) (hτnon t ht)),(fun t ht=>hmin (τ t) (hτpos t ht)),?_,?_,hxlim.comp hτlim,hmlim.comp hτlim⟩
  · intro t ht
    have hh := (hxd (τ t) (hτnon t ht)).comp t (hτd t ht)
    convert hh using 1
    unfold Xp Mp activeXVel shootingG
    have hm := hstate (τ t) (hτnon t ht)
    have hD : η*M (m (τ t))*(b-m (τ t))≠0 := by
      unfold M
      exact (mul_pos (mul_pos hη (mul_pos (lt_of_lt_of_le ha.1 hm.1) (by linarith [hm.2,hnb,hb.2]))) (by linarith [hm.2,hnb])).ne'
    change X (x (τ t))*activeF b H c (m (τ t))=X (x (τ t))*(activeF b H c (m (τ t))/(η*M (m (τ t))*(b-m (τ t))))*(η*M (m (τ t))*(b-m (τ t)))
    rw [mul_assoc,div_mul_cancel₀ _ hD]
  · intro t ht
    have hh := (hmd (τ t) (hτnon t ht)).comp t (hτd t ht)
    convert hh using 1
    unfold Xp Mp activeMVel shootingW
    simp only [Function.comp_apply]
    have hm := hstate (τ t) (hτnon t ht)
    have hmb : m (τ t)≠b := (lt_of_le_of_lt hm.2 hnb).ne
    rw [shooting_nullcline b k _ hb.1.ne' hmb,activeB_factor b k (x (τ t)) (m (τ t)) hmb]
    ring

end
end ViramelisIV
#print axioms ViramelisIV.critical_connection_given_in_physical_time