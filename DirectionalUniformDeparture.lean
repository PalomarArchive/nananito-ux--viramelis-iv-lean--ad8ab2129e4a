module
public import ShootingUniformDeparture
public import JointClippedShooting

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem directional_shooting_uniform_departure (Z : ℝ→ℝ→ℝ×ℝ) (ell : ℝ→ℝ) (A N a b l H c η j κ χ T C : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A) (hAa : A<a) (ha : 0<a ∧ a<l)
    (haN : a<N) (hNb : N<b) (hl : l<b) (hη : 0<η)
    (hT : 0<T) (hell : ContinuousAt ell 0) (hell0 : ell 0=l)
    (hC : 0≤C) (hdep : ∀ p t,t∈Icc 0 T → dist (Z p t) (Z 0 t)≤C*|p|)
    (hroot : ∃ R>0,∀ p,|p|<R → activeF b H (c+χ*p) (ell p)=0)
    (hFa : 0<shootingF b j a ∧ shootingF b j a<1)
    (hZ : ∀ p,Z p 0=(shootingF b (j+κ*p) a,a) ∧
      ∀ t,HasDerivAt (Z p) (paramShooting b H c j η κ χ (p,clampRect A N (Z p t))) t) :
    ∃ d∈Ioo 0 T,∃ ε>0,∀ p,|p|<ε → ∀ t∈Ioc 0 d,a<(Z p t).2 := by
  let ρ:=min (min (shootingF b j a) (1-shootingF b j a)) (min (a-A) (min (N-a) (l-a)))/4
  have hρ : 0<ρ := div_pos (lt_min (lt_min hFa.1 (sub_pos.mpr hFa.2))
    (lt_min (sub_pos.mpr hAa) (lt_min (sub_pos.mpr haN) (sub_pos.mpr ha.2)))) (by norm_num)
  have hcont : Continuous (Z 0) := continuous_iff_continuousAt.mpr fun t=>((hZ 0).2 t).continuousAt
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ),dist (Z 0 t) (Z 0 0)<ρ :=
    (Metric.tendsto_nhds.mp (show Tendsto (Z 0) (𝓝 0) (𝓝 (Z 0 0)) from hcont.continuousAt.tendsto)) ρ hρ
  obtain ⟨τ,hτ,hτB⟩ := Metric.mem_nhds_iff.mp hnear
  let d:=min (τ/2) (T/2)
  have hd : 0<d := lt_min (div_pos hτ (by norm_num)) (div_pos hT (by norm_num))
  have hdT : d<T := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let ε:=ρ/(C+1)
  have hε : 0<ε := div_pos hρ (by linarith)
  have hEll : ∀ᶠ p in 𝓝 0,(a+l)/2<ell p ∧ ell p<b :=
    (continuousAt_const.eventually_lt hell (by rw [hell0]; linarith [ha.2])).and
      (hell.eventually_lt continuousAt_const (by rw [hell0]; exact hl))
  obtain ⟨r,hr,hrB⟩ := Metric.eventually_nhds_iff.mp hEll
  obtain ⟨R,hR,hroot'⟩ := hroot
  refine ⟨d,⟨hd,hdT⟩,min ε (min r R),lt_min hε (lt_min hr hR),?_⟩
  intro k hk'
  have hk : |k|<ε := lt_of_lt_of_le hk' (min_le_left _ _)
  have hEll' := hrB (by rw [Real.dist_eq,sub_zero]; exact lt_of_lt_of_le hk' (le_trans (min_le_right _ _) (min_le_left _ _)))
  let x:=fun t=>(Z k t).1
  let m:=fun t=>(Z k t).2
  have hclose : ∀ t∈Icc 0 d,dist (Z k t) (Z 0 0)<2*ρ := by
    intro t ht
    have htBall : t∈Metric.ball (0:ℝ) τ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      have h := min_le_left (τ/2) (T/2)
      linarith [ht.2]
    have hnear' : dist (Z 0 t) (Z 0 0)<ρ := hτB htBall
    have hh := hdep k t ⟨ht.1,le_trans ht.2 hdT.le⟩
    have hCk := (lt_div_iff₀ (show 0<C+1 by linarith)).mp hk
    have hsmall : C*|k|<ρ := by nlinarith [abs_nonneg k]
    linarith [dist_triangle (Z k t) (Z 0 t) (Z 0 0)]
  have hstate : ∀ t∈Icc 0 d,(0<x t ∧ x t<1) ∧ (A<m t ∧ m t<N ∧ m t<ell k) := by
    intro t ht
    have h := hclose t ht
    rw [(hZ 0).1,Prod.dist_eq,max_lt_iff] at h
    simp only [mul_zero,add_zero] at h
    change dist (x t) (shootingF b j a)<2*ρ ∧ dist (m t) a<2*ρ at h
    rw [Real.dist_eq,Real.dist_eq,abs_lt,abs_lt] at h
    have h1 := min_le_left (min (shootingF b j a) (1-shootingF b j a)) (min (a-A) (min (N-a) (l-a)))
    have h2 := min_le_right (min (shootingF b j a) (1-shootingF b j a)) (min (a-A) (min (N-a) (l-a)))
    have h3 := min_le_left (shootingF b j a) (1-shootingF b j a)
    have h4 := min_le_right (shootingF b j a) (1-shootingF b j a)
    have h5 := min_le_left (a-A) (min (N-a) (l-a))
    have h6 := min_le_right (a-A) (min (N-a) (l-a))
    have h7 := min_le_left (N-a) (l-a)
    have h8 := min_le_right (N-a) (l-a)
    unfold ρ at h
    exact ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,by linarith [h.2.1],by linarith [h.2.2],by linarith [h.2.2,hEll'.1]⟩
  have hxd : ∀ t∈Icc 0 d,HasDerivAt x (X (x t)*shootingG b H (c+χ*k) η (m t)) t := by
    intro t ht
    have hh := hstate t ht
    have hclip : clampRect A N (Z k t)=Z k t := clampRect_eq A N _ ⟨⟨hh.1.1.le,hh.1.2.le⟩,⟨hh.2.1.le,hh.2.2.1.le⟩⟩
    have h := (hZ k).2 t
    rw [hclip] at h
    unfold paramShooting shootingVector at h
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have hmd : ∀ t∈Icc 0 d,HasDerivAt m (shootingW b (j+κ*k) x m t) t := by
    intro t ht
    have hh := hstate t ht
    have hclip : clampRect A N (Z k t)=Z k t := clampRect_eq A N _ ⟨⟨hh.1.1.le,hh.1.2.le⟩,⟨hh.2.1.le,hh.2.2.1.le⟩⟩
    have h := (hZ k).2 t
    rw [hclip] at h
    unfold paramShooting shootingVector at h
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have h0 := (hZ k).1
  exact shooting_departure_region x m 0 d a b (ell k) H (c+χ*k) (j+κ*k) η hb ⟨ha.1,by linarith [hEll'.1,ha.2]⟩ hEll'.2 hη (hroot' k (lt_of_lt_of_le hk' (le_trans (min_le_right _ _) (min_le_right _ _)))) hd
    ⟨congrArg Prod.snd h0,congrArg Prod.fst h0⟩ (fun t ht=>⟨(hstate t ht).1,lt_trans hA (hstate t ht).2.1,(hstate t ht).2.2.2⟩) hxd hmd

end
end ViramelisIV
#print axioms ViramelisIV.directional_shooting_uniform_departure