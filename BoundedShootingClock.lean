module
public import ShootingTimeChange

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem bounded_shooting_clock (q : ℝ→ℝ) (a n b η : ℝ)
    (ha : 0<a) (hnb : n<b) (hb : b<1) (hη : 0<η)
    (hq : ∀ t,q t∈Icc a n) (hqLip : LipschitzWith 1 q) :
    ∃ τ : ℝ→ℝ, τ 0=0 ∧ (∀ t≥0,0≤τ t) ∧ Tendsto τ atTop atTop ∧
      (∀ s≥0,∀ t>s, τ s<τ t) ∧
      ∀ t,HasDerivAt τ (η*M (q (τ t))*(b-q (τ t))) t := by
  let F:=fun t=>η*M (q t)*(b-q t)
  let K : ℝ≥0 := ⟨2*η,by positivity⟩
  let L : ℝ≥0 := ⟨η,hη.le⟩
  have hLip : LipschitzWith K F := LipschitzWith.of_dist_le_mul (by
    intro t u
    let p:=q t
    let r:=q u
    have hp : 0≤p ∧ p≤1 := ⟨le_trans ha.le (hq t).1,by linarith [(hq t).2,hnb,hb]⟩
    have hr : 0≤r ∧ r≤1 := ⟨le_trans ha.le (hq u).1,by linarith [(hq u).2,hnb,hb]⟩
    have hM : 0≤M r ∧ M r≤1 := by unfold M; exact ⟨mul_nonneg hr.1 (sub_nonneg.mpr hr.2),by nlinarith [sq_nonneg (r-1/2)]⟩
    have hMd : |M p-M r|≤|p-r| := by
      rw [show M p-M r=(p-r)*(1-p-r) by unfold M; ring,abs_mul]
      have h : |1-p-r|≤1 := by rw [abs_le]; constructor <;> linarith [hp.1,hp.2,hr.1,hr.2]
      nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (p-r))]
    have hbp : 0≤b-p ∧ b-p≤1 := ⟨by linarith [(hq t).2,hnb],by linarith [hp.1,hb]⟩
    have h1 : |(M p-M r)*(b-p)|≤|p-r| := by
      rw [abs_mul,abs_of_nonneg hbp.1]
      nlinarith [mul_le_mul hMd hbp.2 hbp.1 (abs_nonneg (p-r))]
    have h2 : |M r*(r-p)|≤|p-r| := by
      rw [abs_mul,abs_of_nonneg hM.1,abs_sub_comm r p]
      nlinarith [mul_le_mul_of_nonneg_right hM.2 (abs_nonneg (p-r))]
    have h3 : |M p*(b-p)-M r*(b-r)|≤2*|p-r| := by
      rw [show M p*(b-p)-M r*(b-r)=(M p-M r)*(b-p)+M r*(r-p) by ring]
      linarith [abs_add_le ((M p-M r)*(b-p)) (M r*(r-p))]
    have hq' := hqLip.dist_le_mul t u
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at hq'
    change |F t-F u|≤2*η*|t-u|
    have he : F t-F u=η*(M p*(b-p)-M r*(b-r)) := by unfold F p r; ring
    rw [he,abs_mul,abs_of_pos hη]
    nlinarith [mul_le_mul_of_nonneg_left h3 hη.le,mul_le_mul_of_nonneg_left hq' hη.le])
  have hRange (t : ℝ) : 0<F t ∧ F t≤η := by
    have ht:=hq t
    have ht' : 0<q t ∧ q t<b := ⟨lt_of_lt_of_le ha ht.1,lt_of_le_of_lt ht.2 hnb⟩
    have hm' : 0<M (q t) ∧ M (q t)≤1 := by
      unfold M
      exact ⟨mul_pos ht'.1 (by linarith [ht'.2,hb]),by nlinarith [sq_nonneg (q t-1/2)]⟩
    have h := mul_le_mul hm'.2 (show b-q t≤1 by linarith [ht'.1,hb]) (by linarith [ht'.2]) (by norm_num : (0:ℝ)≤1)
    exact ⟨mul_pos (mul_pos hη hm'.1) (by linarith [ht'.2]),by unfold F; nlinarith [mul_le_mul_of_nonneg_left h hη.le]⟩
  have hBound : ∀ t,‖F t‖≤(L:ℝ) := fun t=>by rw [Real.norm_eq_abs,abs_of_pos (hRange t).1]; exact (hRange t).2
  obtain ⟨τ,hτ0,hτd⟩ := bounded_lipschitz_ode_global F (0:ℝ) K L hLip hBound
  let d:=η*a*(1-n)*(b-n)
  have hd : 0<d := mul_pos (mul_pos (mul_pos hη ha) (by linarith)) (sub_pos.mpr hnb)
  have hF : ∀ t,d≤F t := by
    intro t
    have hh:=hq t
    have hM : a*(1-n)≤M (q t) := by
      unfold M
      exact mul_le_mul hh.1 (by linarith [hh.2]) (by linarith [hnb,hb]) (le_trans ha.le hh.1)
    have h1:=mul_le_mul_of_nonneg_left hM hη.le
    have h2:=mul_le_mul h1 (show b-n≤b-q t by linarith [hh.2]) (sub_nonneg.mpr hnb.le)
      (mul_nonneg hη.le (by unfold M; exact mul_nonneg (le_trans ha.le hh.1) (by linarith [hh.2,hnb,hb])))
    unfold F d
    nlinarith only [h2]
  have hτc : Continuous τ := continuous_iff_continuousAt.mpr fun t=>(hτd t).continuousAt
  have hτge : ∀ t≥0,d*t≤τ t := by
    intro t ht
    have hh := right_deriv_lower_bound τ (fun u=>F (τ u)) 0 t d ht hτc.continuousOn
      (fun u hu=>(hτd u).hasDerivWithinAt) (fun u hu=>hF (τ u))
    rw [hτ0,sub_zero,sub_zero] at hh
    exact hh
  have hτnon : ∀ t≥0,0≤τ t := fun t ht=>le_trans (mul_nonneg hd.le ht) (hτge t ht)
  refine ⟨τ,hτ0,hτnon,?_,?_,hτd⟩
  · apply Filter.tendsto_atTop.mpr
    intro r
    filter_upwards [eventually_ge_atTop (max 0 (r/d))] with t ht
    have hh:= (div_le_iff₀ hd).mp (le_trans (le_max_right 0 (r/d)) ht)
    exact le_trans (by linarith) (hτge t (le_trans (le_max_left 0 (r/d)) ht))
  · intro s hs t hst
    have hh := right_deriv_lower_bound τ (fun u=>F (τ u)) s t d hst.le hτc.continuousOn
      (fun u hu=>(hτd u).hasDerivWithinAt) (fun u hu=>hF (τ u))
    linarith [mul_pos hd (sub_pos.mpr hst)]

end
end ViramelisIV
#print axioms ViramelisIV.bounded_shooting_clock
