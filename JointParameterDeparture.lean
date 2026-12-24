module
public import JointParameterClipped
public import ShootingUniformDeparture

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem joint_uniform_departure
    (Z : CriticalParams→ℝ→ℝ→ℝ×ℝ) (A N hi j R T : ℝ) (p0 : CriticalParams)
    (hA0 : 0<A) (hR : 0<R) (hT : 0<T)
    (hgood : ∀ p,dist p p0≤R → jointParameterGood A N hi j p)
    (hZ : ∀ p,dist p p0≤R → ∀ k,Z p k 0=(shootingF (center p.1) k (leftThreshold p.1),leftThreshold p.1) ∧
        ∀ t,HasDerivAt (Z p k) (clippedShootingField A N (center p.1) (height p.1) p.2.1 k p.2.2 (Z p k t)) t)
    (hdep : ∀ e>0,∃ δ>0,∀ p,dist p p0<δ → dist p p0≤R ∧
        ∀ t∈Icc 0 T,dist (Z p j t) (Z p0 j t)<e) :
    ∃ d∈Ioo 0 T,∃ δ>0,∀ p,dist p p0<δ → ∀ t∈Ioc 0 d,leftThreshold p.1<(Z p j t).2 := by
  have hp0 : dist p0 p0≤R := by simpa using hR.le
  let a:=leftThreshold p0.1
  let b:=center p0.1
  let l:=rootL p0.1 p0.2.1
  let x0:=shootingF b j a
  obtain ⟨hb,hb1,ha,hal,hln,hnj,hN,hNb,hAN,_,_,hx0,hx01⟩ :=
    joint_parameter_good_geometry A N hi j p0 hA0 (hgood p0 hp0)
  have hAa : A<a := (hgood p0 hp0).2.2.2.2.2.1
  have haN : a<N := by linarith [hal,hln,hnj,hN]
  let ρ:=min (min x0 (1-x0)) (min (a-A) (min (N-a) (l-a)))/4
  have hρ : 0<ρ := div_pos (lt_min (lt_min hx0 (sub_pos.mpr hx01))
    (lt_min (sub_pos.mpr hAa) (lt_min (sub_pos.mpr haN) (sub_pos.mpr hal)))) (by norm_num)
  have hcont : Continuous (Z p0 j) := continuous_iff_continuousAt.mpr fun t=>((hZ p0 hp0 j).2 t).continuousAt
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ),dist (Z p0 j t) (Z p0 j 0)<ρ :=
    (Metric.tendsto_nhds.mp hcont.continuousAt.tendsto) ρ hρ
  obtain ⟨τ,hτ,hτB⟩ := Metric.mem_nhds_iff.mp hnear
  let d:=min (τ/2) (T/2)
  have hd : 0<d := lt_min (div_pos hτ (by norm_num)) (div_pos hT (by norm_num))
  have hdT : d<T := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨δ0,hδ0,hD⟩ := hdep ρ hρ
  have hlC : ContinuousAt (fun p : CriticalParams=>rootL p.1 p.2.1) p0 := by unfold rootL center height; fun_prop
  have hlE : ∀ᶠ p in 𝓝 p0,(a+l)/2<rootL p.1 p.2.1 := continuousAt_const.eventually_lt hlC (by change (a+l)/2<l; linarith [hal])
  obtain ⟨δl,hδl,hlB⟩ := Metric.eventually_nhds_iff.mp hlE
  refine ⟨d,⟨hd,hdT⟩,min δ0 δl,lt_min hδ0 hδl,?_⟩
  intro p hp
  obtain ⟨hpR,hD'⟩ := hD p (lt_of_lt_of_le hp (min_le_left _ _))
  have hl' := hlB (lt_of_lt_of_le hp (min_le_right _ _))
  let a':=leftThreshold p.1
  let b':=center p.1
  let l':=rootL p.1 p.2.1
  let x:=fun t=>(Z p j t).1
  let m:=fun t=>(Z p j t).2
  obtain ⟨hb',hb1',ha',hal',hln',hnj',hN',hNb',hAN',_,_,_,_⟩ :=
    joint_parameter_good_geometry A N hi j p hA0 (hgood p hpR)
  have hη : 0<p.2.2 := (hgood p hpR).2.2.2.2.1
  have hf : activeF b' (height p.1) p.2.1 l'=0 := (root_zero p.1 p.2.1 (hgood p hpR).2.2.2.1.le).1
  have hclose : ∀ t∈Icc 0 d,dist (Z p j t) (Z p0 j 0)<2*ρ := by
    intro t ht
    have htBall : t∈Metric.ball (0:ℝ) τ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      linarith [min_le_left (τ/2) (T/2),ht.2]
    have hnear' : dist (Z p0 j t) (Z p0 j 0)<ρ := hτB htBall
    have hh := hD' t ⟨ht.1,le_trans ht.2 hdT.le⟩
    linarith [dist_triangle (Z p j t) (Z p0 j t) (Z p0 j 0)]
  have hstate : ∀ t∈Icc 0 d,(0<x t ∧ x t<1) ∧ (A<m t ∧ m t<N ∧ m t<l') := by
    intro t ht
    have h := hclose t ht
    rw [(hZ p0 hp0 j).1,Prod.dist_eq,max_lt_iff] at h
    change dist (x t) x0<2*ρ ∧ dist (m t) a<2*ρ at h
    rw [Real.dist_eq,Real.dist_eq,abs_lt,abs_lt] at h
    have h1 := min_le_left (min x0 (1-x0)) (min (a-A) (min (N-a) (l-a)))
    have h2 := min_le_right (min x0 (1-x0)) (min (a-A) (min (N-a) (l-a)))
    have h3 := min_le_left x0 (1-x0)
    have h4 := min_le_right x0 (1-x0)
    have h5 := min_le_left (a-A) (min (N-a) (l-a))
    have h6 := min_le_right (a-A) (min (N-a) (l-a))
    have h7 := min_le_left (N-a) (l-a)
    have h8 := min_le_right (N-a) (l-a)
    unfold ρ at h
    exact ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,by linarith [h.2.1],by linarith [h.2.2],by linarith [h.2.2,hl']⟩
  have hxd (t : ℝ) (ht : t∈Icc 0 d) : HasDerivAt x (X (x t)*shootingG b' (height p.1) p.2.1 p.2.2 (m t)) t := by
    have hh := hstate t ht
    have hclip : clampRect A N (Z p j t)=Z p j t := clampRect_eq A N _ ⟨⟨hh.1.1.le,hh.1.2.le⟩,⟨hh.2.1.le,hh.2.2.1.le⟩⟩
    have h := (hZ p hpR j).2 t
    rw [clippedShootingField,Function.comp_apply,hclip] at h
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have hmd (t : ℝ) (ht : t∈Icc 0 d) : HasDerivAt m (shootingW b' j x m t) t := by
    have hh := hstate t ht
    have hclip : clampRect A N (Z p j t)=Z p j t := clampRect_eq A N _ ⟨⟨hh.1.1.le,hh.1.2.le⟩,⟨hh.2.1.le,hh.2.2.1.le⟩⟩
    have h := (hZ p hpR j).2 t
    rw [clippedShootingField,Function.comp_apply,hclip] at h
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have h0 := (hZ p hpR j).1
  exact shooting_departure_region x m 0 d a' b' l' (height p.1) p.2.1 j p.2.2 ⟨hb',hb1'⟩ ⟨ha',hal'⟩
    (lt_trans hln' (lt_trans hnj' (lt_trans hN' hNb'))) hη hf hd
    ⟨congrArg Prod.snd h0,congrArg Prod.fst h0⟩ (fun t ht=>⟨(hstate t ht).1,lt_trans hA0 (hstate t ht).2.1,(hstate t ht).2.2.2⟩) hxd hmd

end
end ViramelisIV
#print axioms ViramelisIV.joint_uniform_departure