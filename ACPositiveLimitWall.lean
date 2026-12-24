module
public import ACXSmooth

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_positive_x_limit_excludes_wall (a b c k η s p r : ℝ) (x m B : ℝ→ℝ)
    (ha : 0<a) (hb : 0<b ∧ b<1) (hc : 0<c) (hη : 0<η)
    (hp : p<1) (hr : 0<r)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hxmax : ∀ t≥s,x t≤p)
    (hxlim : Tendsto x atTop (𝓝 r)) :
    ∃ t≥s,∀ u≥t,m u≠a := by
  let V:=η*(2+|k|)
  have hV : 0<V := mul_pos hη (by positivity)
  let δ:=c/(V+1)
  have hδ : 0<δ := div_pos hc (by linarith)
  have hVδ : V*δ≤c := by
    unfold δ
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (show 0<V+1 by linarith)).mpr
    nlinarith [hc]
  let D:=(r/2)*(1-p)*(c/2)
  have hD : 0<D := mul_pos (mul_pos (by linarith) (sub_pos.mpr hp)) (by linarith)
  have hE : ∀ᶠ t in atTop,r/2<x t ∧ r-D*δ/4<x t ∧ x t<r+D*δ/4 := by
    filter_upwards [(tendsto_order.mp hxlim).1 (r/2) (by linarith),
      (tendsto_order.mp hxlim).1 (r-D*δ/4) (by linarith [mul_pos hD hδ]),
      (tendsto_order.mp hxlim).2 (r+D*δ/4) (by linarith [mul_pos hD hδ])] with t h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨T,hT⟩:=eventually_atTop.1 hE
  refine ⟨max s T,le_max_left _ _,?_⟩
  intro t ht hm
  have hts : s≤t := le_trans (le_max_left s T) ht
  have htT : T≤t := le_trans (le_max_right s T) ht
  have hsolt := ac_filippov_after_mono a b c k η s t x m B hsol hts
  have htend : t≤t+δ := le_add_of_nonneg_right hδ.le
  obtain ⟨hxAc,_,hd⟩:=hsolt.2 (t+δ) htend
  have hder : ∀ᵐ u ∂volume,u∈Icc t (t+δ) → deriv x u≤ -D := by
    filter_upwards [hd] with u hu
    intro hu'
    have hsu : s≤u := le_trans hts hu'.1
    have huT : T≤u := le_trans htT hu'.1
    have hspeed := (ac_filippov_speed_bound a b c k η t x m B ha hb hη hsolt u hu'.1).2
    rw [hm] at hspeed
    have hmle : m u-a≤c := by
      calc
        _≤|m u-a| := le_abs_self _
        _≤V*(u-t) := hspeed
        _≤V*δ := mul_le_mul_of_nonneg_left (by linarith [hu'.2]) hV.le
        _≤c := hVδ
    have hgain : fullF a c (m u)≤ -c/2 := by
      have hh := (hsol.1 u hsu).2
      have hmmax : max 0 (m u-a)≤c := max_le hc.le hmle
      have hM : 0≤max 0 (m u-a) := le_max_left _ _
      unfold fullF fullGain
      nlinarith [mul_le_mul_of_nonneg_right (show 1-m u≤1 by linarith [hh.1]) hM]
    have hX : (r/2)*(1-p)≤X (x u) := by
      unfold X
      exact mul_le_mul (hT u huT).1.le (by linarith [hxmax u hsu]) (by linarith) (by linarith [(hsol.1 u hsu).1.1])
    have hX0 : 0≤X (x u) := by unfold X; exact mul_nonneg (hsol.1 u hsu).1.1.le (sub_nonneg.mpr (hsol.1 u hsu).1.2.le)
    rw [((hu hu').1).deriv]
    unfold D
    calc
      _≤ X (x u)*(-c/2) := mul_le_mul_of_nonneg_left hgain hX0
      _≤ -((r/2)*(1-p)*(c/2)) := by nlinarith [mul_le_mul_of_nonneg_right hX (show 0≤c/2 by linarith)]
  have hh:=ac_deriv_upper_bound x t (t+δ) (-D) htend hxAc hder
  have h1: r-D*δ/4<x (t+δ) := (hT _ (le_trans htT htend)).2.1
  have h2: x t<r+D*δ/4 := (hT _ htT).2.2
  nlinarith [mul_pos hD hδ]

end
end ViramelisIV
#print axioms ViramelisIV.ac_positive_x_limit_excludes_wall
