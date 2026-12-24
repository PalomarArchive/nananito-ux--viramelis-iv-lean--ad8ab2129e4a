module
public import AncientCompactificationAt
public import JointAncientCompactFamily

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 800000

abbrev AncientPT := ShootingFullParams×ℝ

def ancientPTDomain (p0 : ShootingFullParams) (ρ : ℝ) : Set AncientPT :=
  closedBall p0 ρ ×ˢ Iio (0:ℝ)

def jointAncientCompactAtMap (p0 : ShootingFullParams) (ρ : ℝ)
    (Y : ShootingFullParams→ℝ→ℝ) (Z : ShootingFullParams→ℝ)
    (hYc : ∀ p∈closedBall p0 ρ,∀ t<0,ContinuousAt (Y p) t)
    (hlim : ∀ p∈closedBall p0 ρ,Tendsto (Y p) atBot (𝓝 (Z p))) (z:AncientPT) :
    C(SmoothUnitInterval,ℝ) := by
  classical
  exact if hz:z∈ancientPTDomain p0 ρ then
    ancientCompactMapAt (Y z.1) (Z z.1) z.2 hz.2 (hYc z.1 hz.1) (hlim z.1 hz.1)
  else 0

theorem joint_ancient_compact_at_eval (p0 : ShootingFullParams) (ρ : ℝ)
    (Y : ShootingFullParams→ℝ→ℝ) (Z : ShootingFullParams→ℝ)
    (hYc : ∀ p∈closedBall p0 ρ,∀ t<0,ContinuousAt (Y p) t)
    (hlim : ∀ p∈closedBall p0 ρ,Tendsto (Y p) atBot (𝓝 (Z p)))
    (z:AncientPT) (hz:z∈ancientPTDomain p0 ρ) (v:SmoothUnitInterval) :
    jointAncientCompactAtMap p0 ρ Y Z hYc hlim z v=ancientCompactifyAt (Y z.1) (Z z.1) z.2 v := by
  unfold jointAncientCompactAtMap
  rw [dite_eq_left hz]
  rfl

theorem joint_ancient_compact_at_lipschitz (p0 : ShootingFullParams) (ρ : ℝ)
    (Y : ShootingFullParams→ℝ→ℝ) (Z : ShootingFullParams→ℝ)
    (hYc : ∀ p∈closedBall p0 ρ,∀ t<0,ContinuousAt (Y p) t)
    (hlim : ∀ p∈closedBall p0 ρ,Tendsto (Y p) atBot (𝓝 (Z p))) (L B:ℝ≥0)
    (hLip : ∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q)
    (hTime : ∀ p∈closedBall p0 ρ,∀ s<0,∀ t<0,|Y p s-Y p t|≤B*|s-t|) :
    LipschitzOnWith (L+B) (jointAncientCompactAtMap p0 ρ Y Z hYc hlim) (ancientPTDomain p0 ρ) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro v
  change ‖jointAncientCompactAtMap p0 ρ Y Z hYc hlim z v-
    jointAncientCompactAtMap p0 ρ Y Z hYc hlim w v‖≤_
  rw [joint_ancient_compact_at_eval p0 ρ Y Z hYc hlim z hz,
      joint_ancient_compact_at_eval p0 ρ Y Z hYc hlim w hw,Real.norm_eq_abs]
  have hz1 : z.1∈closedBall p0 ρ := hz.1
  have hw1 : w.1∈closedBall p0 ρ := hw.1
  have hz2 : z.2<0 := hz.2
  have hw2 : w.2<0 := hw.2
  have ha : dist z.1 w.1≤dist z w := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hb : |z.2-w.2|≤dist z w := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_right _ _
  change |ancientCompactifyAt (Y z.1) (Z z.1) z.2 v-ancientCompactifyAt (Y w.1) (Z w.1) w.2 v|≤((L:ℝ)+(B:ℝ))*dist z w
  unfold ancientCompactifyAt
  by_cases hv : (v:ℝ)≤0
  · rw [ite_eq_left hv,ite_eq_left hv]
    have hZ : |Z z.1-Z w.1|≤(L:ℝ)*dist z.1 w.1 := by
      apply le_of_tendsto (((hlim z.1 hz1).sub (hlim w.1 hw1)).abs)
      filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht using hLip z.1 hz1 w.1 hw1 t ht
    calc
      _≤(L:ℝ)*dist z.1 w.1 := hZ
      _≤(L:ℝ)*dist z w := mul_le_mul_of_nonneg_left ha L.2
      _≤_ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right B.2) dist_nonneg
  · rw [ite_eq_right hv,ite_eq_right hv]
    let t:=Real.log (v:ℝ)+z.2
    let s:=Real.log (v:ℝ)+w.2
    have hlog := Real.log_nonpos v.2.1 v.2.2
    have ht : t<0 := by unfold t; linarith
    have hs : s<0 := by unfold s; linarith
    have h1:=hLip z.1 hz1 w.1 hw1 t ht
    have h2:=hTime w.1 hw1 t ht s hs
    have h3:=abs_add_le (Y z.1 t-Y w.1 t) (Y w.1 t-Y w.1 s)
    rw [show (Y z.1 t-Y w.1 t)+(Y w.1 t-Y w.1 s)=Y z.1 t-Y w.1 s by ring] at h3
    have he : |t-s|=|z.2-w.2| := by unfold t s; congr 1; ring
    rw [he] at h2
    change |Y z.1 t-Y w.1 s|≤_
    calc
      _ ≤ |Y z.1 t-Y w.1 t|+|Y w.1 t-Y w.1 s| := h3
      _ ≤ (L:ℝ)*dist z w+(B:ℝ)*dist z w := add_le_add (le_trans h1 (mul_le_mul_of_nonneg_left ha L.2)) (le_trans h2 (mul_le_mul_of_nonneg_left hb B.2))
      _ = _ := by ring

end
end ViramelisIV
#print axioms ViramelisIV.joint_ancient_compact_at_eval
#print axioms ViramelisIV.joint_ancient_compact_at_lipschitz
