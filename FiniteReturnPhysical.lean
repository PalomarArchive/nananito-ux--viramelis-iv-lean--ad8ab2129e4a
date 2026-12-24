module
public import FiniteClockClamp
public import BoundedShootingClock
public import ShootingPhysicalConnection

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem finite_return_in_physical_time (x m : ℝ→ℝ) (a b n H c k η T : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<n) (hn : n<b) (hη : 0<η)
    (hk : k<shootingK0 b) (hFn : shootingF b k n=1) (hFa : 0<shootingF b k a)
    (hT : 0<T) (hcx : Continuous x) (hcm : Continuous m)
    (hstart : m 0=a ∧ x 0=shootingF b k a)
    (hreturn : m T=a ∧ shootingF b k a<x T)
    (hstate : ∀ t∈Icc 0 T,(0<x t ∧ x t<1) ∧ m t∈Icc a n)
    (hmin : ∀ t∈Ioo 0 T,m t∈Ioo a n)
    (hxd : ∀ t∈Icc 0 T,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t∈Icc 0 T,HasDerivAt m (shootingW b k x m t) t) :
    ∃ (U : ℝ) (xp mp : ℝ→ℝ),0<U ∧ Continuous xp ∧ Continuous mp ∧
      (mp 0=a ∧ xp 0=shootingF b k a) ∧ mp U=a ∧ shootingF b k a<xp U ∧
      (∀ t∈Icc 0 U,(0<xp t ∧ xp t<1) ∧ mp t∈Icc a n) ∧
      (∀ t∈Ioo 0 U,mp t∈Ioo a n) ∧
      (∀ t∈Icc 0 U,HasDerivAt xp (activeXVel b H c (xp t) (mp t)) t) ∧
      (∀ t∈Icc 0 U,HasDerivAt mp (activeMVel b η k (xp t) (mp t)) t) := by
  let q:=fun t=>m (clampReal 0 T t)
  have hq : ∀ t,q t∈Icc a n := fun t=>(hstate _ (clampReal_mem 0 T t hT.le)).2
  have hF := shooting_F_strictMono b k hb.1 hk
  have hW : ∀ t∈Icc 0 T,|shootingW b k x m t|≤1 := by
    intro t ht
    have hh := (hstate t ht).2
    have hm : m t∈Ioo 0 b := ⟨lt_of_lt_of_le ha.1 hh.1,lt_of_le_of_lt hh.2 hn⟩
    have hF0:=hF.monotoneOn ⟨ha.1,lt_trans ha.2 hn⟩ hm hh.1
    have hF1:=hF.monotoneOn hm ⟨lt_trans ha.1 ha.2,hn⟩ hh.2
    rw [hFn] at hF1
    have hx := (hstate t ht).1
    rw [shootingW,abs_le]
    constructor <;> linarith [hx.1,hx.2]
  have hqLip : LipschitzWith 1 q := finite_shooting_height_clamp_lipschitz m T hT.le hcm
    (fun t ht=>⟨shootingW b k x m t,hW t ht,hmd t ht⟩)
  obtain ⟨τ,hτ0,hτnon,hτlim,hτmono,hτd⟩ := bounded_shooting_clock q a n b η ha.1 hn hb.2 hη hq hqLip
  have hτc : Continuous τ := continuous_iff_continuousAt.mpr fun t=>(hτd t).continuousAt
  obtain ⟨V,hV1,hV2⟩ := ((eventually_ge_atTop (1:ℝ)).and (tendsto_atTop.mp hτlim (T+1))).exists
  obtain ⟨U,hU,hτU⟩ := intermediate_value_Icc (show (0:ℝ)≤V by linarith) hτc.continuousOn
    (show T∈Icc (τ 0) (τ V) from ⟨by rw [hτ0]; exact hT.le,by linarith⟩)
  have hU0 : 0<U := lt_of_le_of_ne hU.1 (by intro h; rw [←h,hτ0] at hτU; linarith)
  have hτI (t : ℝ) (ht : t∈Icc 0 U) : τ t∈Icc 0 T := by
    refine ⟨hτnon t ht.1,?_⟩
    rcases eq_or_lt_of_le ht.2 with h|h
    · rw [h,hτU]
    · exact le_of_lt (by rw [←hτU]; exact hτmono t ht.1 U h)
  have hτI' (t : ℝ) (ht : t∈Ioo 0 U) : τ t∈Ioo 0 T := by
    refine ⟨?_,?_⟩
    · rw [←hτ0]; exact hτmono 0 le_rfl t ht.1
    · rw [←hτU]; exact hτmono t ht.1.le U ht.2
  let xp:=x∘τ
  let mp:=m∘τ
  refine ⟨U,xp,mp,hU0,hcx.comp hτc,hcm.comp hτc,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨by change m (τ 0)=a; rw [hτ0,hstart.1],by change x (τ 0)=shootingF b k a; rw [hτ0,hstart.2]⟩
  · change m (τ U)=a
    rw [hτU,hreturn.1]
  · change shootingF b k a<x (τ U)
    rw [hτU]
    exact hreturn.2
  · intro t ht
    exact hstate _ (hτI t ht)
  · intro t ht
    exact hmin _ (hτI' t ht)
  · intro t ht
    have hτ := hτd t
    rw [show q (τ t)=m (τ t) from congrArg m (clampReal_eq 0 T _ (hτI t ht))] at hτ
    have hh := (hxd (τ t) (hτI t ht)).comp t hτ
    convert hh using 1
    unfold xp mp activeXVel shootingG
    have hm := (hstate (τ t) (hτI t ht)).2
    have hD : η*M (m (τ t))*(b-m (τ t))≠0 := by
      unfold M
      exact (mul_pos (mul_pos hη (mul_pos (lt_of_lt_of_le ha.1 hm.1) (by linarith [hm.2,hn,hb.2]))) (by linarith [hm.2,hn])).ne'
    simp only [Function.comp_apply]
    rw [mul_assoc,div_mul_cancel₀ _ hD]
  · intro t ht
    have hτ := hτd t
    rw [show q (τ t)=m (τ t) from congrArg m (clampReal_eq 0 T _ (hτI t ht))] at hτ
    have hh := (hmd (τ t) (hτI t ht)).comp t hτ
    convert hh using 1
    unfold xp mp activeMVel shootingW
    simp only [Function.comp_apply]
    have hm := (hstate (τ t) (hτI t ht)).2
    have hmb : m (τ t)≠b := (lt_of_le_of_lt hm.2 hn).ne
    rw [shooting_nullcline b k _ hb.1.ne' hmb,activeB_factor b k (x (τ t)) (m (τ t)) hmb]
    ring

end
end ViramelisIV
#print axioms ViramelisIV.finite_return_in_physical_time
