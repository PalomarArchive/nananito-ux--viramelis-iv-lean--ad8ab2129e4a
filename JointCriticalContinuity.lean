module
public import JointParameterRobust

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

def jointCriticalParameter (p : CriticalParams) : ℝ := shootingCriticalParameter p.1 p.2.1 p.2.2

theorem joint_critical_side_stable (p0 : CriticalParams) (j : ℝ)
    (hq : 1/2<p0.1) (hq1 : p0.1<1) (hc : 0<p0.2.1) (hH : p0.2.1<height p0.1) (hη : 0<p0.2.2)
    (hj : j∈Ioo (shootingDl (leftThreshold p0.1) (rootL p0.1 p0.2.1)) (shootingK0 (center p0.1))) :
    (j<jointCriticalParameter p0 → ∀ᶠ p in 𝓝 p0,j<jointCriticalParameter p) ∧
    (jointCriticalParameter p0<j → ∀ᶠ p in 𝓝 p0,jointCriticalParameter p<j) := by
  let a:=leftThreshold p0.1
  let b:=center p0.1
  let l:=rootL p0.1 p0.2.1
  let H:=height p0.1
  let c:=p0.2.1
  let η:=p0.2.2
  let k:=jointCriticalParameter p0
  obtain ⟨hl1,hl2,_,_⟩ := roots_order p0.1 c hq hq1.le hc hH
  have ha : 0<a ∧ a<l := ⟨by unfold a leftThreshold; linarith,hl1⟩
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have hab : 2*b=1+a := by unfold a b leftThreshold center; ring
  have hf : activeF b H c l=0 := (root_zero p0.1 c hH.le).1
  have hcrit := (shooting_critical_parameter_spec p0.1 c η hq hq1 hc hH hη).1
  obtain ⟨hi,A,N,W,hjhi,hkhi,hhi,hA,hAa,hN,hNb,hW,hEsc,hRet⟩ :=
    critical_connection_global_outcomes a b l H c η k j hb ha hl2 hab hη hf hcrit hj
  have hgood0 : jointParameterGood A N hi j p0 := ⟨hq,hq1,hc,hH,hη,hAa,hj.1,hjhi,hhi.2,hN,hNb⟩
  obtain ⟨R,Z,hR,hgood,hZ,hdep⟩ := joint_clipped_family_local A N hi j p0 hA hgood0
  have hp0 : dist p0 p0≤R := by simpa using hR.le
  obtain ⟨_,_,_,_,_,_,_,_,hAN,_,_,_,_⟩ := joint_parameter_good_geometry A N hi j p0 hA hgood0
  have hmatch := identical_clipped_paths (W j) (Z p0 j) A N b H c j η hb hA hAN hNb hη
    ((hW j).1.trans (hZ p0 hp0 j).1.symm) (hW j).2 (hZ p0 hp0 j).2
  have hbaseE : j<k → j∈robustEscape (fun q t=>(Z p0 q t).2) (shootingN a) a := by
    intro h
    obtain ⟨T,hT,hE,hstay⟩ := hEsc h
    refine ⟨T,hT,?_,?_⟩
    · change shootingN a j<(Z p0 j T).2
      rw [←hmatch T hT.le]; exact hE
    · intro t ht
      change a<(Z p0 j t).2
      rw [←hmatch t ht.1.le]; exact hstay t ht
  have hbaseR : k<j → j∈robustReturn (fun q t=>(Z p0 q t).2) (shootingN a) a := by
    intro h
    obtain ⟨T,hT,hR,hstay⟩ := hRet h
    refine ⟨T,hT,?_,?_⟩
    · change (Z p0 j T).2<a
      rw [←hmatch T hT.le]; exact hR
    · intro t ht
      change (Z p0 j t).2<shootingN a j
      rw [←hmatch t ht.1]; exact hstay t ht
  have horder (p : CriticalParams) (hp : dist p p0≤R) :
      (j∈robustEscape (fun q t=>(Z p q t).2) (shootingN (leftThreshold p.1)) (leftThreshold p.1) → j<jointCriticalParameter p) ∧
      (j∈robustReturn (fun q t=>(Z p q t).2) (shootingN (leftThreshold p.1)) (leftThreshold p.1) → jointCriticalParameter p<j) := by
    have hg := hgood p hp
    obtain ⟨hq',hq1',hc',hH',hη',hAa',hlo',hjhi',hhi',hN',hNb'⟩:=hg
    obtain ⟨hb',hb1',ha',hal',hln',hnj',_,_,_,_,_,_,_⟩ := joint_parameter_good_geometry A N hi j p hA (hgood p hp)
    have hab' : 2*center p.1=1+leftThreshold p.1 := by unfold center leftThreshold; ring
    exact clipped_family_exit_side_order (Z p) A N (leftThreshold p.1) (center p.1) (rootL p.1 p.2.1) (height p.1)
      p.2.1 p.2.2 hi (jointCriticalParameter p) j ⟨hb',hb1'⟩ ⟨hA,hAa'⟩ ⟨ha',hal'⟩
      ⟨lt_trans hln' (lt_trans hnj' hN'),hNb'⟩ hab' hη' (root_zero p.1 p.2.1 hH'.le).1
      ⟨lt_trans hlo' hjhi',hhi'⟩ hN' ⟨hlo',hjhi'⟩ (shooting_critical_parameter_spec p.1 p.2.1 p.2.2 hq' hq1' hc' hH' hη').1 (hZ p hp)
  constructor
  · intro hj'
    obtain ⟨δ,hδ,hE⟩ := joint_robust_escape_stable Z A N hi j R p0 hA hR hgood hZ hdep (hbaseE hj')
    filter_upwards [Metric.ball_mem_nhds p0 hδ] with p hp
    obtain ⟨hpR,he⟩ := hE p hp
    exact (horder p hpR).1 he
  · intro hj'
    obtain ⟨δ,hδ,hR'⟩ := joint_robust_return_stable Z A N hi j R p0 hA hR hgood hZ hdep (hbaseR hj')
    filter_upwards [Metric.ball_mem_nhds p0 hδ] with p hp
    obtain ⟨hpR,he⟩ := hR' p hp
    exact (horder p hpR).2 he

theorem joint_critical_parameter_continuous (p0 : CriticalParams)
    (hq : 1/2<p0.1) (hq1 : p0.1<1) (hc : 0<p0.2.1) (hH : p0.2.1<height p0.1) (hη : 0<p0.2.2) :
    ContinuousAt jointCriticalParameter p0 := by
  let k:=jointCriticalParameter p0
  let lo:=shootingDl (leftThreshold p0.1) (rootL p0.1 p0.2.1)
  let hi:=shootingK0 (center p0.1)
  have hk : k∈Ioo lo hi := (shooting_critical_parameter_spec p0.1 p0.2.1 p0.2.2 hq hq1 hc hH hη).1.1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨jL,hjL,hjLk⟩ := exists_between (max_lt hk.1 (show k-ε<k by linarith))
  obtain ⟨jR,hjRk,hjR⟩ := exists_between (lt_min hk.2 (show k<k+ε by linarith))
  have hjL0 : jL∈Ioo lo hi := ⟨lt_of_le_of_lt (le_max_left _ _) hjL,lt_trans hjLk hk.2⟩
  have hjR0 : jR∈Ioo lo hi := ⟨lt_trans hk.1 hjRk,lt_of_lt_of_le hjR (min_le_left _ _)⟩
  have heL := (joint_critical_side_stable p0 jL hq hq1 hc hH hη hjL0).1 hjLk
  have heR := (joint_critical_side_stable p0 jR hq hq1 hc hH hη hjR0).2 hjRk
  filter_upwards [heL,heR] with p hL hR
  rw [Real.dist_eq,abs_lt]
  change -ε<jointCriticalParameter p-k ∧ jointCriticalParameter p-k<ε
  constructor <;> linarith [le_max_right lo (k-ε),min_le_right hi (k+ε)]

end
end ViramelisIV
#print axioms ViramelisIV.joint_critical_side_stable
#print axioms ViramelisIV.joint_critical_parameter_continuous