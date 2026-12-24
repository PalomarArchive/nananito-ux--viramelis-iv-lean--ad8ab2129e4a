module
public import Mathlib.Analysis.ODE.Gronwall
public import ArticleCriticalDerivative
public import JointClippedShooting

@[expose] public section


open Set Filter Metric MeasureTheory
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem article_critical_cost_positive (q c η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η) :
    ∃ d>0,HasDerivAt (fun z=>shootingCriticalParameter q z η) d c := by
  obtain ⟨x,m,E,Ik,Ic,_,_,_,_,_,_,_,_,_,_,hIk,hIc,_,_,hd⟩ :=
    article_critical_cost_derivative q c η hq hq1 hc hH hη
  exact ⟨Ic/Ik,div_pos hIc hIk,hd⟩

theorem article_critical_cost_strictMono (q η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hη : 0<η) :
    StrictMonoOn (fun c=>shootingCriticalParameter q c η) (Ioo 0 (height q)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (height q))
  · intro c hc
    obtain ⟨d,hd,hder⟩ := article_critical_cost_positive q c η hq hq1 hc.1 hc.2 hη
    exact hder.continuousAt.continuousWithinAt
  · intro c hc
    rw [interior_Ioo] at hc
    obtain ⟨d,hd,hder⟩ := article_critical_cost_positive q c η hq hq1 hc.1 hc.2 hη
    rwa [hder.deriv]

theorem clipped_shooting_two_parameter_bound (a b H c k η A N T : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hA : 0<A) (hAN : A≤N) (hNb : N<b)
    (ha : 0<a) (hab : a<b) (hT : 0≤T) :
    ∃ L≥0,∀ (c' k' : ℝ) (Z W : ℝ→ℝ×ℝ),
      Z 0=(shootingF b k a,a) → W 0=(shootingF b k' a,a) →
      (∀ t,HasDerivAt Z (clippedShootingField A N b H c k η (Z t)) t) →
      (∀ t,HasDerivAt W (clippedShootingField A N b H c' k' η (W t)) t) →
      ∀ t∈Icc 0 T,dist (W t) (Z t)≤L*(|k'-k|+|c'-c|) := by
  obtain ⟨K,_,hLip,_⟩ := clampRect_extension (shootingVector b H c k η) A N hAN
    (shootingVector_contDiffOn b H c k η A N hb hA hNb hη)
  let d:=a/(b-a)
  let e:=N/(b-N)+1/(η*A*(1-N)*(b-N))
  have hd : 0≤d := div_nonneg ha.le (sub_nonneg.mpr hab.le)
  have he : 0≤e := by
    have hN0 : 0<N := lt_of_lt_of_le hA hAN
    have hN1 : N<1 := lt_trans hNb hb.2
    unfold e
    positivity
  let L:=gronwallBound d K e T
  have hL : 0≤L := by
    have hh := gronwallBound_mono (δ:=d) (ε:=e) hd he K.coe_nonneg hT
    rw [gronwallBound_x0] at hh
    exact le_trans hd hh
  refine ⟨L,hL,?_⟩
  intro c' k' Z W hZ0 hW0 hZ hW t ht
  let v:=|k'-k|+|c'-c|
  have hv : 0≤v := by unfold v; positivity
  have hinit : dist (W 0) (Z 0)≤d*v := by
    rw [hW0,hZ0,shooting_parameter_initial_difference a b k' k ha hab]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hd
  have hdiff (u : ℝ) : dist (clippedShootingField A N b H c' k' η (W u)) (clippedShootingField A N b H c k η (W u))≤e*v := by
    have hh := param_shooting_difference b H c k η (k'-k) (c'-c) A N 1 0 (W u) hb hη hA hAN hNb
    have hc'0 : c+(c'-c)=c' := by ring
    have hk'0 : k+(k'-k)=k' := by ring
    simp only [paramShooting,sub_zero,abs_one,mul_one,mul_zero,add_zero,hc'0,hk'0] at hh
    change dist (clippedShootingField A N b H c' k' η (W u)) (clippedShootingField A N b H c k η (W u)) ≤ _ at hh
    have h1 : 0≤N/(b-N) := div_nonneg (le_trans hA.le hAN) (sub_nonneg.mpr hNb.le)
    have h2 : 0≤1/(η*A*(1-N)*(b-N)) := div_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg hη.le hA.le) (sub_nonneg.mpr (lt_trans hNb hb.2).le)) (sub_nonneg.mpr hNb.le))
    unfold e v
    have h3 := mul_nonneg h1 (abs_nonneg (c'-c))
    have h4 := mul_nonneg h2 (abs_nonneg (k'-k))
    simp only [div_eq_mul_inv,one_mul] at hh h3 h4 ⊢
    nlinarith
  have hh := dist_le_of_approx_trajectories_ODE
      (v:=fun _ z=>clippedShootingField A N b H c k η z)
      (f:=W) (g:=Z) (f':=fun t=>clippedShootingField A N b H c' k' η (W t))
      (g':=fun t=>clippedShootingField A N b H c k η (Z t))
      (a:=0) (b:=T) (K:=K) (εf:=e*v) (εg:=0) (δ:=d*v)
      (fun _=>hLip)
      (fun u hu=>(hW u).continuousAt.continuousWithinAt)
      (fun u hu=>(hW u).hasDerivWithinAt)
      (fun u hu=>hdiff u)
      (fun u hu=>(hZ u).continuousAt.continuousWithinAt)
      (fun u hu=>(hZ u).hasDerivWithinAt)
      (fun u hu=>by simp) hinit t ht
  have hmono := gronwallBound_mono (mul_nonneg hd hv) (mul_nonneg he hv) K.coe_nonneg ht.2
  have hEq : gronwallBound (d*v) (K:ℝ) (e*v) T=L*v := by
    unfold L gronwallBound
    split_ifs with h
    · ring
    · field_simp [h]
  exact le_trans (by simpa only [add_zero,sub_zero] using hh) (hEq ▸ hmono)

end
end ViramelisIV
#print axioms ViramelisIV.article_critical_cost_positive
#print axioms ViramelisIV.article_critical_cost_strictMono
#print axioms ViramelisIV.clipped_shooting_two_parameter_bound