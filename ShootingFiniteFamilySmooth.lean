module
public import FiniteSmoothRectangleHelpers

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 800000

theorem shooting_finite_family_smooth (p0 p:ShootingFullParams) (ρ T A N:ℝ)
    (Lp:ℝ≥0) (Y:ShootingFullParams→ℝ→(ℝ×ℝ))
    (hp:p∈ball p0 ρ) (hA:0<A) (hT:0≤T)
    (hCD:∀ z∈closedBall p0 ρ ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc A N),ContDiffAt ℝ 1 jointFullShootingField z)
    (hgood:∀ q∈closedBall p0 ρ,0<center q.1 ∧ center q.1<1 ∧ N<center q.1 ∧ 0<q.2.2.1)
    (hY:∀ q∈closedBall p0 ρ,∀ t∈Icc 0 T,Y q t∈Ioo (0:ℝ) 1 ×ˢ Ioo A N ∧ HasDerivAt (Y q) (jointFullShootingField (q,Y q t)) t)
    (hLip:∀ q∈closedBall p0 ρ,∀ q'∈closedBall p0 ρ,∀ t∈Icc 0 T,dist (Y q t) (Y q' t)≤Lp*dist q q')
    (hInit:ContDiffAt ℝ (⊤:ℕ∞) (fun q=>Y q 0) p) :
    ∀ t∈Icc 0 T,ContDiffAt ℝ (⊤:ℕ∞) (fun q=>Y q t) p := by
  intro t ht
  have hp' := ball_subset_closedBall hp
  have hC (q:ShootingFullParams) (hq:q∈closedBall p0 ρ) : ContinuousOn (Y q) (Icc 0 T) :=
    fun v hv=>((hY q hq v hv).2).continuousAt.continuousWithinAt
  have hYclosed (q:ShootingFullParams) (hq:q∈closedBall p0 ρ) (v:ℝ) (hv:v∈Icc 0 T) :
      Y q v∈Icc (0:ℝ) 1 ×ˢ Icc A N ∧ HasDerivAt (Y q) (jointFullShootingField (q,Y q v)) v := by
    have hh:=hY q hq v hv
    exact ⟨⟨Ioo_subset_Icc_self hh.1.1,Ioo_subset_Icc_self hh.1.2⟩,hh.2⟩
  obtain ⟨L,hFieldLip⟩:=finite_rectangle_field_lipschitz jointFullShootingField p0 p ρ A N hp' hCD
  obtain ⟨δ,hδ,hmargin⟩:=continuous_rectangle_uniform_margin (Y p) T A N hT (hC p hp')
    (fun v hv=>(hY p hp' v hv).1)
  obtain ⟨n,hn⟩:=exists_nat_gt (max (1:ℝ) (t*(L:ℝ)))
  have hn0 : 0<(n:ℝ) := by linarith [le_max_left (1:ℝ) (t*(L:ℝ))]
  let D:ℝ≥0:=⟨t/n,div_nonneg ht.1 hn0.le⟩
  have hD : 0≤(D:ℝ) := D.2
  have hsmall : (D:ℝ)*(L:ℝ)<1 := by
    change (t/(n:ℝ))*(L:ℝ)<1
    rw [div_mul_eq_mul_div]
    exact (div_lt_one hn0).mpr (lt_of_le_of_lt (le_max_right (1:ℝ) (t*(L:ℝ))) hn)
  have hnD : (n:ℝ)*(D:ℝ)=t := by
    change (n:ℝ)*(t/(n:ℝ))=t
    field_simp [hn0.ne']
  have hsteps (j:ℕ) (hj:j≤n) :
      ContDiffAt ℝ (⊤:ℕ∞) (fun q=>Y q ((j:ℝ)*(D:ℝ))) p := by
    induction j with
    | zero => simpa only [Nat.cast_zero,zero_mul] using hInit
    | succ j ih =>
      have hj' : j≤n := le_trans (Nat.le_succ j) hj
      have hI := ih hj'
      have hseg (v:ℝ) (hv:v∈Icc (0:ℝ) 1) : (j:ℝ)*(D:ℝ)+(D:ℝ)*v∈Icc 0 T := by
        have hcast : ((j:ℝ)+1)≤(n:ℝ) := by exact_mod_cast hj
        have h1:=mul_le_mul_of_nonneg_left hv.2 hD
        have h2:=mul_le_mul_of_nonneg_right hcast hD
        have h3:=mul_nonneg (show 0≤(j:ℝ) by positivity) hD
        have h4:=mul_nonneg hD hv.1
        exact ⟨by linarith,by nlinarith [hnD,ht.2]⟩
      have hnext:=shooting_picard_segment_smooth p0 p ρ T ((j:ℝ)*(D:ℝ)) A N δ D L Lp Y hp hA hδ
        hseg hC hgood hYclosed hLip hFieldLip hsmall hI (fun v hv=>hmargin _ (hseg v hv))
      convert hnext using 1
      funext q
      rw [Nat.cast_succ]
      congr 1
      ring
  simpa only [hnD] using hsteps n le_rfl

end
end ViramelisIV
#print axioms ViramelisIV.shooting_finite_family_smooth
