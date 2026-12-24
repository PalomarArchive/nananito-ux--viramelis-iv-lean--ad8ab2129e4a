module
public import ShootingParameterDependence
public import ShootingExit

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_departure_region (x m : ℝ→ℝ) (s T a b l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<b) (hη : 0<η) (hf : activeF b H c l=0)
    (hsT : s<T) (hstart : m s=a ∧ x s=shootingF b k a)
    (hstate : ∀ t∈Icc s T,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<l))
    (hxd : ∀ t∈Icc s T,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t∈Icc s T,HasDerivAt m (shootingW b k x m t) t) :
    ∀ t∈Ioc s T,a<m t := by
  let w:=shootingW b k x m
  let w':=fun t=>shootingSlope b k (m t)*w t-X (x t)*shootingG b H c η (m t)
  have hwd : ∀ t∈Icc s T,HasDerivAt w (w' t) t := fun t ht=>
    shooting_w_derivative x m t b k H c η (lt_trans (hstate t ht).2.2 hl).ne (hxd t ht) (hmd t ht)
  have hzero : ∀ t∈Icc s T,w t=0 → 0<w' t := by
    intro t ht hw
    have hh := hstate t ht
    have hg := (shooting_g_sign b H c η (m t) l hb hη ⟨hh.2.1,lt_trans hh.2.2 hl⟩ ⟨lt_trans ha.1 ha.2,hl⟩ hf).1.mpr hh.2.2
    have hX : 0<X (x t) := by unfold X; exact mul_pos hh.1.1 (sub_pos.mpr hh.1.2)
    unfold w'
    rw [hw,mul_zero,zero_sub]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hX hg)
  have hws : w s=0 := by unfold w shootingW; rw [hstart.1,hstart.2,sub_self]
  have hwpos : ∀ t∈Ioc s T,0<w t := by
    intro t ht
    obtain ⟨u,hu,hu'⟩ := positive_derivative_right_of_zero w s t (w' s) ht.1
      (hzero s ⟨le_rfl,hsT.le⟩ hws) (hwd s ⟨le_rfl,hsT.le⟩) hws
    exact positive_crossing_impossible_interval w u t 0 hu.2.le
      (fun z hz=>(hwd z ⟨le_trans hu.1.le hz.1,le_trans hz.2 ht.2⟩).continuousAt.continuousWithinAt)
      hu' (fun z hz he=>⟨w' z,hzero z ⟨le_trans hu.1.le hz.1,le_trans hz.2 ht.2⟩ he,
        hwd z ⟨le_trans hu.1.le hz.1,le_trans hz.2 ht.2⟩⟩)
  intro t ht
  have hh := derivative_positive_endpoint m w s t ht.1
    (fun z hz=>(hmd z ⟨hz.1,le_trans hz.2 ht.2⟩).continuousAt.continuousWithinAt)
    (fun z hz=>hmd z ⟨hz.1.le,le_trans hz.2.le ht.2⟩)
    (fun z hz=>hwpos z ⟨hz.1,le_trans hz.2.le ht.2⟩)
  simpa only [hstart.1] using hh

theorem clipped_shooting_uniform_departure (Z : ℝ→ℝ→ℝ×ℝ) (A N a b l H c η j T : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A) (hAa : A<a) (ha : 0<a ∧ a<l)
    (haN : a<N) (hNb : N<b) (hl : l<b) (hη : 0<η)
    (hT : 0<T) (hf : activeF b H c l=0)
    (hFa : 0<shootingF b j a ∧ shootingF b j a<1)
    (hZ : ∀ k,Z k 0=(shootingF b k a,a) ∧
      ∀ t,HasDerivAt (Z k) (clippedShootingField A N b H c k η (Z k t)) t) :
    ∃ d∈Ioo 0 T,∃ ε>0,∀ k,|k-j|<ε → ∀ t∈Ioc 0 d,a<(Z k t).2 := by
  obtain ⟨C,hC,hCB⟩ := clipped_shooting_parameter_bound Z A N b H c η a j T hb hA
    (le_trans hAa.le haN.le) hNb hη ha.1 (lt_trans haN hNb) hT.le hZ
  let ρ:=min (min (shootingF b j a) (1-shootingF b j a)) (min (a-A) (min (N-a) (l-a)))/4
  have hρ : 0<ρ := div_pos (lt_min (lt_min hFa.1 (sub_pos.mpr hFa.2))
    (lt_min (sub_pos.mpr hAa) (lt_min (sub_pos.mpr haN) (sub_pos.mpr ha.2)))) (by norm_num)
  have hcont : Continuous (Z j) := continuous_iff_continuousAt.mpr fun t=>((hZ j).2 t).continuousAt
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ),dist (Z j t) (Z j 0)<ρ :=
    (Metric.tendsto_nhds.mp (show Tendsto (Z j) (𝓝 0) (𝓝 (Z j 0)) from hcont.continuousAt.tendsto)) ρ hρ
  obtain ⟨τ,hτ,hτB⟩ := Metric.mem_nhds_iff.mp hnear
  let d:=min (τ/2) (T/2)
  have hd : 0<d := lt_min (div_pos hτ (by norm_num)) (div_pos hT (by norm_num))
  have hdT : d<T := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let ε:=ρ/(C+1)
  have hε : 0<ε := div_pos hρ (by linarith)
  refine ⟨d,⟨hd,hdT⟩,ε,hε,?_⟩
  intro k hk
  let x:=fun t=>(Z k t).1
  let m:=fun t=>(Z k t).2
  have hclose : ∀ t∈Icc 0 d,dist (Z k t) (Z j 0)<2*ρ := by
    intro t ht
    have htBall : t∈Metric.ball (0:ℝ) τ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      have h := min_le_left (τ/2) (T/2)
      linarith [ht.2]
    have hnear' : dist (Z j t) (Z j 0)<ρ := hτB htBall
    have hh := hCB k t ⟨ht.1,le_trans ht.2 hdT.le⟩
    have hCk := (lt_div_iff₀ (show 0<C+1 by linarith)).mp hk
    have hsmall : C*|k-j|<ρ := by nlinarith [abs_nonneg (k-j)]
    linarith [dist_triangle (Z k t) (Z j t) (Z j 0)]
  have hstate : ∀ t∈Icc 0 d,(0<x t ∧ x t<1) ∧ (A<m t ∧ m t<N ∧ m t<l) := by
    intro t ht
    have h := hclose t ht
    rw [(hZ j).1,Prod.dist_eq,max_lt_iff] at h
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
    exact ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,by linarith [h.2.1],by linarith [h.2.2],by linarith [h.2.2]⟩
  have hxd : ∀ t∈Icc 0 d,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t := by
    intro t ht
    have hh := hstate t ht
    have hclip : clampRect A N (Z k t)=Z k t := clampRect_eq A N _ ⟨⟨hh.1.1.le,hh.1.2.le⟩,⟨hh.2.1.le,hh.2.2.1.le⟩⟩
    have h := (hZ k).2 t
    rw [clippedShootingField,Function.comp_apply,hclip] at h
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have hmd : ∀ t∈Icc 0 d,HasDerivAt m (shootingW b k x m t) t := by
    intro t ht
    have hh := hstate t ht
    have hclip : clampRect A N (Z k t)=Z k t := clampRect_eq A N _ ⟨⟨hh.1.1.le,hh.1.2.le⟩,⟨hh.2.1.le,hh.2.2.1.le⟩⟩
    have h := (hZ k).2 t
    rw [clippedShootingField,Function.comp_apply,hclip] at h
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have h0 := (hZ k).1
  exact shooting_departure_region x m 0 d a b l H c k η hb ha hl hη hf hd
    ⟨congrArg Prod.snd h0,congrArg Prod.fst h0⟩ (fun t ht=>⟨(hstate t ht).1,lt_trans hA (hstate t ht).2.1,(hstate t ht).2.2.2⟩) hxd hmd

end
end ViramelisIV
#print axioms ViramelisIV.shooting_departure_region
#print axioms ViramelisIV.clipped_shooting_uniform_departure
