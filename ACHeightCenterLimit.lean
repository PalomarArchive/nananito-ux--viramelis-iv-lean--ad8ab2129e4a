module
public import ArticleACHighCost

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_filippov_m_speed_general (a b c k η s:ℝ) (x m B:ℝ→ℝ)
    (hb:0≤b ∧ b≤1) (hη:0<η) (hsol:interiorACFilippovAfter a b c k η s x m B) :
    ∀ T≥s,|m T-m s|≤η*(2+|k|)*(T-s) := by
  intro T hT
  obtain ⟨_,hm,hd⟩:=hsol.2 T hT
  have hder : ∀ᵐ t ∂volume,t∈Icc s T → |deriv m t|≤η*(2+|k|) := by
    filter_upwards [hd] with t ht
    intro ht'
    obtain ⟨_,hmd,hB⟩:=ht ht'
    have hst:=hsol.1 t ht'.1
    have hpert:=full_filippov_normal_perturbation a b k (x t) (m t) (B t) hb hst.1.1.le ⟨hst.2.1.le,hst.2.2.le⟩ hB
    have hBabs : |B t|≤2+|k| := by
      have hh:=abs_add_le (B t-inactiveB k (m t)) (inactiveB k (m t))
      rw [sub_add_cancel] at hh
      have hi := abs_sub (1/2:ℝ) (k*m t)
      unfold inactiveB at *
      rw [abs_mul,abs_of_nonneg hst.2.1.le,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))] at hi
      nlinarith [mul_le_mul_of_nonneg_left hst.2.2.le (abs_nonneg k),hst.1.2]
    have hM : 0≤M (m t) ∧ M (m t)≤1 := by
      unfold M
      exact ⟨mul_nonneg hst.2.1.le (sub_nonneg.mpr hst.2.2.le),by nlinarith [sq_nonneg (m t)]⟩
    rw [hmd.deriv,abs_mul,abs_of_nonneg (mul_nonneg hη.le hM.1)]
    calc
      _≤(η*M (m t))*(2+|k|) := mul_le_mul_of_nonneg_left hBabs (mul_nonneg hη.le hM.1)
      _≤_ := by nlinarith [mul_le_mul_of_nonneg_left hM.2 hη.le,mul_le_mul_of_nonneg_right (show η*M (m t)≤η by nlinarith [mul_le_mul_of_nonneg_left hM.2 hη.le]) (show 0≤2+|k| by positivity)]
  exact ac_deriv_abs_bound m s T (η*(2+|k|)) hT hm hder

theorem critical_height_deviation_gain (a b H m ε:ℝ)
    (hab:2*b=1+a) (hH:H=(1-b)^2/2) (hε:0≤ε) (hm:ε≤|m-b|) :
    fullF a H m≤ -min H (ε^2/2) := by
  by_cases h:m≤a
  · rw [fullF_inactive _ _ _ h]
    linarith [min_le_left H (ε^2/2)]
  · rw [fullF_active a b H H m hab hH (le_of_not_ge h)]
    unfold activeF
    have hsq : ε^2≤(m-b)^2 := by
      have hh:=mul_le_mul hm hm hε (abs_nonneg (m-b))
      simpa only [←sq, sq_abs] using hh
    linarith [min_le_right H (ε^2/2)]

theorem ac_positive_x_limit_at_height_center (a b H k η s p r:ℝ) (x m B:ℝ→ℝ)
    (hb:0≤b ∧ b≤1) (hab:2*b=1+a) (hH:H=(1-b)^2/2) (hH0:0<H)
    (hη:0<η) (hp:p<1) (hr:0<r)
    (hsol:interiorACFilippovAfter a b H k η s x m B)
    (hxmax:∀ t≥s,x t≤p) (hxlim:Tendsto x atTop (𝓝 r)) :
    Tendsto m atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let V:=η*(2+|k|)
  have hV:0<V := mul_pos hη (by positivity)
  let δ:=ε/(2*(V+1))
  have hδ:0<δ := div_pos hε (by positivity)
  have hVδ : V*δ≤ε/2 := by
    unfold δ
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (show 0<2*(V+1) by positivity)).mpr
    nlinarith
  let γ:=min H ((ε/2)^2/2)
  have hγ:0<γ := lt_min hH0 (by positivity)
  let D:=(r/2)*(1-p)*γ
  have hD:0<D := mul_pos (mul_pos (by linarith) (sub_pos.mpr hp)) hγ
  have hE : ∀ᶠ t in atTop,r/2<x t ∧ r-D*δ/4<x t ∧ x t<r+D*δ/4 := by
    filter_upwards [(tendsto_order.mp hxlim).1 (r/2) (by linarith),
      (tendsto_order.mp hxlim).1 (r-D*δ/4) (by linarith [mul_pos hD hδ]),
      (tendsto_order.mp hxlim).2 (r+D*δ/4) (by linarith [mul_pos hD hδ])] with t h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨T,hT⟩:=eventually_atTop.1 hE
  filter_upwards [eventually_ge_atTop (max s T)] with t ht
  rw [Real.dist_eq]
  by_contra hn
  push Not at hn
  have hts:s≤t := le_trans (le_max_left s T) ht
  have htT:T≤t := le_trans (le_max_right s T) ht
  have hsolt := ac_filippov_after_mono a b H k η s t x m B hsol hts
  have htend:t≤t+δ := le_add_of_nonneg_right hδ.le
  obtain ⟨hxAc,_,hd⟩:=hsolt.2 (t+δ) htend
  have hder : ∀ᵐ u ∂volume,u∈Icc t (t+δ) → deriv x u≤ -D := by
    filter_upwards [hd] with u hu
    intro hu'
    have hsu:s≤u := le_trans hts hu'.1
    have huT:T≤u := le_trans htT hu'.1
    have hspeed:=ac_filippov_m_speed_general a b H k η t x m B hb hη hsolt u hu'.1
    have hnear : |m u-m t|≤ε/2 := by
      calc
        _≤V*(u-t) := hspeed
        _≤V*δ := mul_le_mul_of_nonneg_left (by linarith [hu'.2]) hV.le
        _≤ε/2 := hVδ
    have hfar : ε/2≤|m u-b| := by
      have hh:=abs_add_le (m t-m u) (m u-b)
      rw [show (m t-m u)+(m u-b)=m t-b by ring,abs_sub_comm (m t) (m u)] at hh
      linarith
    have hgain:fullF a H (m u)≤ -γ := critical_height_deviation_gain a b H (m u) (ε/2) hab hH (by positivity) hfar
    have hX : (r/2)*(1-p)≤X (x u) := by
      unfold X
      exact mul_le_mul (hT u huT).1.le (by linarith [hxmax u hsu]) (by linarith) (hsol.1 u hsu).1.1.le
    have hX0 : 0≤X (x u) := by unfold X; exact mul_nonneg (hsol.1 u hsu).1.1.le (sub_nonneg.mpr (hsol.1 u hsu).1.2.le)
    rw [((hu hu').1).deriv]
    unfold D
    calc
      _≤X (x u)*(-γ) := mul_le_mul_of_nonneg_left hgain hX0
      _≤-((r/2)*(1-p)*γ) := by nlinarith [mul_le_mul_of_nonneg_right hX hγ.le]
  have hh:=ac_deriv_upper_bound x t (t+δ) (-D) htend hxAc hder
  have h1:r-D*δ/4<x (t+δ) := (hT _ (le_trans htT htend)).2.1
  have h2:x t<r+D*δ/4 := (hT _ htT).2.2
  nlinarith [mul_pos hD hδ]

end
end ViramelisIV
#print axioms ViramelisIV.ac_filippov_m_speed_general
#print axioms ViramelisIV.critical_height_deviation_gain
#print axioms ViramelisIV.ac_positive_x_limit_at_height_center
