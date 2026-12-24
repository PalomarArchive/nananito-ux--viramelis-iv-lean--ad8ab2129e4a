module
public import JointParameterDeparture

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem joint_robust_return_stable
    (Z : CriticalParams→ℝ→ℝ→ℝ×ℝ) (A N hi j R : ℝ) (p0 : CriticalParams)
    (hA0 : 0<A) (hR : 0<R)
    (hgood : ∀ p,dist p p0≤R → jointParameterGood A N hi j p)
    (hZ : ∀ p,dist p p0≤R → ∀ k,Z p k 0=(shootingF (center p.1) k (leftThreshold p.1),leftThreshold p.1) ∧
        ∀ t,HasDerivAt (Z p k) (clippedShootingField A N (center p.1) (height p.1) p.2.1 k p.2.2 (Z p k t)) t)
    (hdep : ∀ T≥0,∀ e>0,∃ δ>0,∀ p,dist p p0<δ → dist p p0≤R ∧
        ∀ t∈Icc 0 T,dist (Z p j t) (Z p0 j t)<e)
    (hbase : j∈robustReturn (fun k t=>(Z p0 k t).2) (shootingN (leftThreshold p0.1)) (leftThreshold p0.1)) :
    ∃ δ>0,∀ p,dist p p0<δ → dist p p0≤R ∧
      j∈robustReturn (fun k t=>(Z p k t).2) (shootingN (leftThreshold p.1)) (leftThreshold p.1) := by
  have hp0 : dist p0 p0≤R := by simpa using hR.le
  let a:=fun p : CriticalParams=>leftThreshold p.1
  let n:=fun p : CriticalParams=>shootingN (a p) j
  let M:=fun p t=>(Z p j t).2
  obtain ⟨T,hT,hret,hstay⟩:=hbase
  have hret' : M p0 T<a p0 := hret
  have hstay' : ∀ t∈Icc 0 T,M p0 t<n p0 := hstay
  have hcm : Continuous (M p0) := continuous_snd.comp (continuous_iff_continuousAt.mpr fun t=>((hZ p0 hp0 j).2 t).continuousAt)
  obtain ⟨u,hu,huMax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) T).Nonempty from ⟨0,le_rfl,hT.le⟩) hcm.continuousOn
  let e:=min (a p0-M p0 T) (n p0-M p0 u)/4
  have he : 0<e := div_pos (lt_min (sub_pos.mpr hret') (sub_pos.mpr (hstay' u hu))) (by norm_num)
  obtain ⟨_,_,_,_,_,_,_,_,_,hj,_,_,_⟩ := joint_parameter_good_geometry A N hi j p0 hA0 (hgood p0 hp0)
  have haC : ContinuousAt a p0 := by unfold a leftThreshold; fun_prop
  have hnC : ContinuousAt n p0 := by unfold n shootingN; exact haC.div continuousAt_const (by linarith)
  obtain ⟨δa,hδa,haB⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp haC.tendsto e he)
  obtain ⟨δn,hδn,hnB⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hnC.tendsto e he)
  obtain ⟨δ0,hδ0,hD⟩ := hdep T hT.le e he
  refine ⟨min δ0 (min δa δn),lt_min hδ0 (lt_min hδa hδn),?_⟩
  intro p hp
  obtain ⟨hpR,hD'⟩ := hD p (lt_of_lt_of_le hp (min_le_left _ _))
  have hap : |a p-a p0|<e := by simpa only [Real.dist_eq] using haB (lt_of_lt_of_le hp (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hnp : |n p-n p0|<e := by simpa only [Real.dist_eq] using hnB (lt_of_lt_of_le hp (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hM (t : ℝ) (ht : t∈Icc 0 T) : |M p t-M p0 t|<e := by
    have hh := hD' t ht
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at hh
    exact hh.2
  refine ⟨hpR,T,hT,?_,?_⟩
  · change M p T<a p
    have he' : e≤(a p0-M p0 T)/4 := by unfold e; linarith [min_le_left (a p0-M p0 T) (n p0-M p0 u)]
    linarith [(abs_lt.mp (hM T ⟨hT.le,le_rfl⟩)).2,(abs_lt.mp hap).1]
  · intro t ht
    change M p t<n p
    have he' : e≤(n p0-M p0 u)/4 := by unfold e; linarith [min_le_right (a p0-M p0 T) (n p0-M p0 u)]
    have hh : M p0 t≤M p0 u := huMax ht
    linarith [(abs_lt.mp (hM t ht)).2,(abs_lt.mp hnp).1]

theorem joint_robust_escape_stable
    (Z : CriticalParams→ℝ→ℝ→ℝ×ℝ) (A N hi j R : ℝ) (p0 : CriticalParams)
    (hA0 : 0<A) (hR : 0<R)
    (hgood : ∀ p,dist p p0≤R → jointParameterGood A N hi j p)
    (hZ : ∀ p,dist p p0≤R → ∀ k,Z p k 0=(shootingF (center p.1) k (leftThreshold p.1),leftThreshold p.1) ∧
        ∀ t,HasDerivAt (Z p k) (clippedShootingField A N (center p.1) (height p.1) p.2.1 k p.2.2 (Z p k t)) t)
    (hdep : ∀ T≥0,∀ e>0,∃ δ>0,∀ p,dist p p0<δ → dist p p0≤R ∧
        ∀ t∈Icc 0 T,dist (Z p j t) (Z p0 j t)<e)
    (hbase : j∈robustEscape (fun k t=>(Z p0 k t).2) (shootingN (leftThreshold p0.1)) (leftThreshold p0.1)) :
    ∃ δ>0,∀ p,dist p p0<δ → dist p p0≤R ∧
      j∈robustEscape (fun k t=>(Z p k t).2) (shootingN (leftThreshold p.1)) (leftThreshold p.1) := by
  have hp0 : dist p0 p0≤R := by simpa using hR.le
  let a:=fun p : CriticalParams=>leftThreshold p.1
  let n:=fun p : CriticalParams=>shootingN (a p) j
  let M:=fun p t=>(Z p j t).2
  obtain ⟨T,hT,hret,hstay⟩:=hbase
  have hret' : n p0<M p0 T := hret
  have hstay' : ∀ t∈Ioc 0 T,a p0<M p0 t := hstay
  obtain ⟨d,hd,δd,hδd,hdepart⟩ := joint_uniform_departure Z A N hi j R T p0 hA0 hR hT hgood hZ (hdep T hT.le)
  have hcm : Continuous (M p0) := continuous_snd.comp (continuous_iff_continuousAt.mpr fun t=>((hZ p0 hp0 j).2 t).continuousAt)
  obtain ⟨u,hu,huMin⟩ := isCompact_Icc.exists_isMinOn (show (Icc d T).Nonempty from ⟨d,le_rfl,hd.2.le⟩) hcm.continuousOn
  let e:=min (M p0 T-n p0) (M p0 u-a p0)/4
  have he : 0<e := div_pos (lt_min (sub_pos.mpr hret') (sub_pos.mpr (hstay' u ⟨lt_of_lt_of_le hd.1 hu.1,hu.2⟩))) (by norm_num)
  obtain ⟨_,_,_,_,_,_,_,_,_,hj,_,_,_⟩ := joint_parameter_good_geometry A N hi j p0 hA0 (hgood p0 hp0)
  have haC : ContinuousAt a p0 := by unfold a leftThreshold; fun_prop
  have hnC : ContinuousAt n p0 := by unfold n shootingN; exact haC.div continuousAt_const (by linarith)
  obtain ⟨δa,hδa,haB⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp haC.tendsto e he)
  obtain ⟨δn,hδn,hnB⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hnC.tendsto e he)
  obtain ⟨δ0,hδ0,hD⟩ := hdep T hT.le e he
  refine ⟨min δ0 (min δd (min δa δn)),lt_min hδ0 (lt_min hδd (lt_min hδa hδn)),?_⟩
  intro p hp
  obtain ⟨hpR,hD'⟩ := hD p (lt_of_lt_of_le hp (min_le_left _ _))
  have hpd : dist p p0<δd := lt_of_lt_of_le hp (le_trans (min_le_right _ _) (min_le_left _ _))
  have hap : |a p-a p0|<e := by simpa only [Real.dist_eq] using haB (lt_of_lt_of_le hp (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hnp : |n p-n p0|<e := by simpa only [Real.dist_eq] using hnB (lt_of_lt_of_le hp (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hM (t : ℝ) (ht : t∈Icc 0 T) : |M p t-M p0 t|<e := by
    have hh := hD' t ht
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at hh
    exact hh.2
  refine ⟨hpR,T,hT,?_,?_⟩
  · change n p<M p T
    have he' : e≤(M p0 T-n p0)/4 := by unfold e; linarith [min_le_left (M p0 T-n p0) (M p0 u-a p0)]
    linarith [(abs_lt.mp (hM T ⟨hT.le,le_rfl⟩)).1,(abs_lt.mp hnp).2]
  · intro t ht
    change a p<M p t
    by_cases h : t≤d
    · exact hdepart p hpd t ⟨ht.1,h⟩
    · have he' : e≤(M p0 u-a p0)/4 := by unfold e; linarith [min_le_right (M p0 T-n p0) (M p0 u-a p0)]
      have hh : M p0 u≤M p0 t := huMin ⟨(lt_of_not_ge h).le,ht.2⟩
      linarith [(abs_lt.mp (hM t ⟨ht.1.le,ht.2⟩)).1,(abs_lt.mp hap).2]

end
end ViramelisIV
#print axioms ViramelisIV.joint_robust_return_stable
#print axioms ViramelisIV.joint_robust_escape_stable