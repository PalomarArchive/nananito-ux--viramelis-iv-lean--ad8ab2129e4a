module
public import ACNormalLimit
public import ArticleJointCriticalSmooth

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_x_uniform_negative_limit (a b c k η s δ:ℝ) (x m B:ℝ→ℝ)
    (hδ:0<δ) (hsol:interiorACFilippovAfter a b c k η s x m B)
    (hF:∀ t≥s,fullF a c (m t)≤ -δ) :
    Tendsto x atTop (𝓝 0) := by
  let S:=s+1
  have hS:s<S := by unfold S; linarith
  exact logit_decay_limit_zero x (fun t=>fullF a c (m t)) S δ hδ
    (fun t ht=>(hsol.1 t (hS.le.trans ht)).1)
    (fun t ht=>ac_x_smooth a b c k η s x m B hsol t (lt_of_lt_of_le hS ht))
    (fun t ht=>hF t (hS.le.trans ht))

theorem full_gain_height_bound (q m c:ℝ) :
    fullF (leftThreshold q) c m≤height q-c := by
  by_cases h : m≤leftThreshold q
  · rw [fullF_inactive _ _ _ h]
    unfold height
    nlinarith
  · have hh:=fullF_active (leftThreshold q) (center q) (height q) c m
      (by unfold leftThreshold center; ring) (by unfold height center; ring) (le_of_not_ge h)
    rw [hh]
    unfold activeF
    nlinarith [sq_nonneg (m-center q)]

theorem article_ac_high_verification_cost (q c η k s:ℝ) (x m B:ℝ→ℝ)
    (hq:1/2≤q) (hq1:q≤1) (hη:0<η) (hk:0≤k) (hc:height q<c)
    (hsol:interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (extinctionM k)) := by
  have hx:=ac_x_uniform_negative_limit (leftThreshold q) (center q) c k η s (c-height q) x m B (by linarith) hsol
    (fun t _=>by linarith [full_gain_height_bound q (m t) c])
  exact ⟨hx,ac_normal_limit_given_x_zero (leftThreshold q) (center q) c k η s x m B
    (by unfold center; constructor <;> linarith) hk hη hsol hx⟩

theorem article_ac_uninformative_private_signal (c η k s:ℝ) (x m B:ℝ→ℝ)
    (hη:0<η) (hk:0≤k) (hc:0<c)
    (hsol:interiorACFilippovAfter (leftThreshold (1/2)) (center (1/2)) c k η s x m B) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (extinctionM k)) := by
  exact article_ac_high_verification_cost (1/2) c η k s x m B le_rfl (by norm_num) hη hk (by simpa [height] using hc) hsol

theorem extinction_m_positive_k (k:ℝ) (hk:0<k) : extinctionM k=min 1 (1/(2*k)) := by
  unfold extinctionM
  by_cases h:k≤1/2
  · rw [ite_eq_left h,min_eq_left]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  · rw [ite_eq_right h,min_eq_right]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [lt_of_not_ge h])

end
end ViramelisIV
#print axioms ViramelisIV.ac_x_uniform_negative_limit
#print axioms ViramelisIV.full_gain_height_bound
#print axioms ViramelisIV.article_ac_high_verification_cost
#print axioms ViramelisIV.article_ac_uninformative_private_signal
#print axioms ViramelisIV.extinction_m_positive_k
