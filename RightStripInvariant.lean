module
public import RightEnergy
public import ShootingUnique

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem right_deriv_continuous_upgrade_local (f g : ℝ→ℝ) (L R t : ℝ)
    (ht : t∈Ioo L R) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ u∈Ioo L R,HasDerivWithinAt f (g u) (Ioi u) u) :
    HasDerivAt f (g t) t := by
  let G:=fun u=>f L+∫ z in L..u,g z
  have he (u : ℝ) (hu : u∈Ioo L R) : G u=f u := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1.le hf.continuousOn
      (fun z hz=>hd z ⟨hz.1,lt_trans hz.2 hu.2⟩) (hg.intervalIntegrable L u)
    unfold G
    linarith
  have hI := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable L t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hG : HasDerivAt G (g t) t := hI.const_add (f L)
  apply hG.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact (he u hu).symm

theorem active_contact_derivative (x m v : ℝ→ℝ) (s a b η k t : ℝ)
    (hab : a<b) (ht : s<t) (hmt : m t=b)
    (hcx : Continuous x) (hcm : Continuous m)
    (hmd : ∀ u≥s,HasDerivWithinAt m (v u) (Ioi u) u)
    (hactive : ∀ u≥s,a<m u → v u=activeMVel b η k (x u) (m u)) :
    HasDerivAt m (activeMVel b η k (x t) b) t := by
  have hnear : ∀ᶠ u in 𝓝 t,a<m u := hcm.continuousAt (Ioi_mem_nhds (show a<m t by rw [hmt]; exact hab))
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhds_iff.mp hnear
  let ε:=min (δ/2) ((t-s)/2)
  have hε : 0<ε := lt_min (by positivity) (div_pos (sub_pos.mpr ht) (by norm_num))
  have hg : Continuous (fun u=>activeMVel b η k (x u) (m u)) := by unfold activeMVel M activeB; fun_prop
  suffices hfull : HasDerivAt m (activeMVel b η k (x t) (m t)) t by simpa only [hmt] using hfull
  apply right_deriv_continuous_upgrade_local m (fun u=>activeMVel b η k (x u) (m u)) (t-ε) (t+ε) t
    ⟨by linarith,by linarith⟩ hcm hg
  intro u hu
  have hεle : ε≤δ/2 := min_le_left _ _
  have hus : s≤u := by have h := min_le_right (δ/2) ((t-s)/2); linarith [hu.1]
  have huBall : u∈Metric.ball t δ := by
    rw [Metric.mem_ball,Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hma : a<m u := hδb huBall
  have h := hmd u hus
  rw [hactive u hus hma] at h
  exact h

theorem right_lower_strip_invariant (x m v : ℝ→ℝ) (s a b η k : ℝ)
    (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η) (hd : 1/2-k*b<0)
    (hcx : Continuous x) (hcm : Continuous m) (hs : m s<b)
    (hmd : ∀ u≥s,HasDerivWithinAt m (v u) (Ioi u) u)
    (hactive : ∀ u≥s,a<m u → v u=activeMVel b η k (x u) (m u)) :
    ∀ t≥s,m t<b := by
  intro t ht
  have h := positive_crossing_impossible_interval (fun u=>-m u) s t (-b) ht hcm.neg.continuousOn
    (by linarith) (by
      intro u hu hmu
      have hmb : m u=b := by linarith
      have hsu : s<u := lt_of_le_of_ne hu.1 (by intro h; rw [← h] at hmb; linarith)
      have hd' := active_contact_derivative x m v s a b η k u hab hsu hmb hcx hcm hmd hactive
      refine ⟨-activeMVel b η k (x u) b,?_,hd'.neg⟩
      unfold activeMVel activeB M
      simp only [sub_self,mul_zero,add_zero]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hη (mul_pos hb.1 (sub_pos.mpr hb.2))) hd))
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.right_deriv_continuous_upgrade_local
#print axioms ViramelisIV.active_contact_derivative
#print axioms ViramelisIV.right_lower_strip_invariant
