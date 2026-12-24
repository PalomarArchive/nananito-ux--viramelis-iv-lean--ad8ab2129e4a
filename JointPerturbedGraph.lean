module
public import JointCriticalSeparationTiny
public import DirectionalPerturbedGraph

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

def fullGraphN (p : ShootingFullParams) : ℝ := shootingN (leftThreshold p.1) p.2.2.2
def fullGraphL (p : ShootingFullParams) : ℝ := rootL p.1 p.2.1
def fullPhysicalGraph (Y : ShootingFullParams→ℝ→ℝ) (ε : ℝ) (p : ShootingFullParams) (u : ℝ) : ℝ :=
  fullGraphN p-u*Y p (Real.log (u/ε))

theorem full_graphN_continuousAt (p : ShootingFullParams) (hk : p.2.2.2<1) : ContinuousAt fullGraphN p := by
  unfold fullGraphN shootingN
  have hh : ContinuousAt (fun z:ShootingFullParams=>leftThreshold z.1) p := by unfold leftThreshold; fun_prop
  exact hh.div (by fun_prop) (by linarith)

theorem full_graphL_continuous (p : ShootingFullParams) : ContinuousAt fullGraphL p := by
  unfold fullGraphL rootL center height
  fun_prop

theorem joint_perturbed_graph_valid (Y : ShootingFullParams→ℝ→ℝ) (p0 : ShootingFullParams) (ε ρ L U : ℝ)
    (hq : 1/2<p0.1) (hq1 : p0.1<1) (hc : 0<p0.2.1) (hH : p0.2.1<height p0.1)
    (hη : 0<p0.2.2.1) (hk : p0.2.2.2<1)
    (hl : 0<fullGraphL p0 ∧ fullGraphL p0<fullGraphN p0 ∧ fullGraphN p0<center p0.1)
    (hε : 0<ε ∧ ε<1) (hρ : 0<ρ) (hL : 0<L) (hU : L≤U)
    (hY : ∀ p∈closedBall p0 ρ,(∀ t≤0,Y p t∈Icc L U) ∧
        ∀ t<0,HasDerivAt (Y p) (jointSaddleField (p,ε*Real.exp t,Y p t)) t) :
    let d:=min ε ((fullGraphN p0-fullGraphL p0)/(2*U))
    0<d ∧ ∃ δ>0,∀ p∈ball p0 δ,
      Tendsto (fullPhysicalGraph Y ε p) (𝓝[>] 0) (𝓝 (fullGraphN p)) ∧
      ∀ u∈Ioo 0 d,fullGraphL p<fullPhysicalGraph Y ε p u ∧ fullPhysicalGraph Y ε p u<fullGraphN p ∧
        HasDerivAt (fullPhysicalGraph Y ε p)
        (-(shootingF (center p.1) p.2.2.2 (fullPhysicalGraph Y ε p u)-(1-u))/
         (X (1-u)*shootingG (center p.1) (height p.1) p.2.1 p.2.2.1 (fullPhysicalGraph Y ε p u))) u := by
  dsimp only
  let n0:=fullGraphN p0
  let l0:=fullGraphL p0
  let d:=min ε ((n0-l0)/(2*U))
  have hU0 : 0<U := lt_of_lt_of_le hL hU
  have hd : 0<d := lt_min hε.1 (div_pos (sub_pos.mpr hl.2.1) (by positivity))
  have hdε : d≤ε := min_le_left _ _
  have hd1 : d<1 := lt_of_le_of_lt hdε hε.2
  have hdn : d≤(n0-l0)/(2*U) := min_le_right _ _
  have hnc := full_graphN_continuousAt p0 hk
  have hlc := full_graphL_continuous p0
  have hbC : ContinuousAt (fun p:ShootingFullParams=>center p.1) p0 := by unfold center; fun_prop
  have hHC : ContinuousAt (fun p:ShootingFullParams=>height p.1) p0 := by unfold height; fun_prop
  have hqC : ContinuousAt (fun p:ShootingFullParams=>p.1) p0 := by fun_prop
  have hcC : ContinuousAt (fun p:ShootingFullParams=>p.2.1) p0 := by fun_prop
  have heC : ContinuousAt (fun p:ShootingFullParams=>p.2.2.1) p0 := by fun_prop
  have hkC : ContinuousAt (fun p:ShootingFullParams=>p.2.2.2) p0 := by fun_prop
  have e1 : ∀ᶠ p in 𝓝 p0,(3*n0+l0)/4<fullGraphN p := continuousAt_const.eventually_lt hnc (by unfold n0 l0; linarith [hl.2.1])
  have e4 : ∀ᶠ p in 𝓝 p0,fullGraphL p<(n0+3*l0)/4 := hlc.eventually_lt continuousAt_const (by unfold n0 l0; linarith [hl.2.1])
  have e5 : ∀ᶠ p in 𝓝 p0,0<fullGraphL p := continuousAt_const.eventually_lt hlc hl.1
  have e2 : ∀ᶠ p in 𝓝 p0,fullGraphN p<center p.1 := hnc.eventually_lt hbC hl.2.2
  have e3 : ∀ᶠ p in 𝓝 p0,p.2.2.2<1 := hkC.eventually_lt continuousAt_const hk
  have eq1 : ∀ᶠ p in 𝓝 p0,1/2<p.1 := continuousAt_const.eventually_lt hqC hq
  have eq2 : ∀ᶠ p in 𝓝 p0,p.1<1 := hqC.eventually_lt continuousAt_const hq1
  have ec1 : ∀ᶠ p in 𝓝 p0,0<p.2.1 := continuousAt_const.eventually_lt hcC hc
  have ec2 : ∀ᶠ p in 𝓝 p0,p.2.1<height p.1 := hcC.eventually_lt hHC hH
  have ee : ∀ᶠ p in 𝓝 p0,0<p.2.2.1 := continuousAt_const.eventually_lt heC hη
  have hnear : ∀ᶠ p in 𝓝 p0, p∈closedBall p0 ρ ∧ (3*n0+l0)/4<fullGraphN p ∧
    fullGraphL p<(n0+3*l0)/4 ∧ 0<fullGraphL p ∧ fullGraphN p<center p.1 ∧ p.2.2.2<1 ∧
      1/2<p.1 ∧ p.1<1 ∧ 0<p.2.1 ∧ p.2.1<height p.1 ∧ 0<p.2.2.1 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ),e1,e4,e5,e2,e3,eq1,eq2,ec1,ec2,ee] with p hp h1 h4 h5 h2 h3 hq1 hq2 hc1 hc2 he
    exact ⟨ball_subset_closedBall hp,h1,h4,h5,h2,h3,hq1,hq2,hc1,hc2,he⟩
  obtain ⟨δ,hδ,hδB⟩:=Metric.eventually_nhds_iff.mp hnear
  refine ⟨hd,δ,hδ,?_⟩
  intro p hp
  obtain ⟨hpρ,hnl,hEll,hEll0,hnb,hkp,hq',hq1',hc',hH',hη'⟩:=hδB (mem_ball.mp hp)
  let a:=leftThreshold p.1
  let b:=center p.1
  let l:=fullGraphL p
  let n:=fullGraphN p
  let H:=height p.1
  let G:=fullPhysicalGraph Y ε p
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have hab : 2*b=1+a := by unfold a b leftThreshold center; ring
  have hf : activeF b H p.2.1 l=0 := (root_zero p.1 p.2.1 hH'.le).1
  have hYp : ∀ t<0,Y p t∈Icc L U ∧ HasDerivAt (Y p)
      (saddleRegularField b n H p.2.1 p.2.2.2 p.2.2.1 (ε*Real.exp t) (Y p t)) t :=
    fun t ht=>⟨(hY p hpρ).1 t ht.le,(hY p hpρ).2 t ht⟩
  have hGeom (u : ℝ) (hu : u∈Ioo 0 d) : l<G u ∧ G u<n := by
    have ht : Real.log (u/ε)<0 := Real.log_neg (div_pos hu.1 hε.1)
      ((div_lt_iff₀ hε.1).mpr (by simpa using lt_of_lt_of_le hu.2 hdε))
    have hYt := (hYp _ ht).1
    have h1 : u*Y p (Real.log (u/ε))≤u*U := mul_le_mul_of_nonneg_left hYt.2 hu.1.le
    have h2 : u*U<(n0-l0)/2 := by
      have hh := (lt_div_iff₀ (show 0<2*U by positivity)).mp (lt_of_lt_of_le hu.2 hdn)
      linarith
    refine ⟨?_,?_⟩
    · change fullGraphL p<fullGraphN p-u*Y p (Real.log (u/ε))
      linarith
    · change fullGraphN p-u*Y p (Real.log (u/ε))<fullGraphN p
      exact sub_lt_self _ (mul_pos hu.1 (lt_of_lt_of_le hL hYt.1))
  have hFn : shootingF b p.2.2.2 n=1 := shooting_N_nullcline_exact a b p.2.2.2 hb.1 hkp hab hnb
  obtain ⟨hDer,hlim⟩ := local_physical_graph_of_ancient (Y p) b n H p.2.1 p.2.2.2 p.2.2.1 ε d L U
    hε.1 ⟨hd,hdε,hd1⟩ hnb hFn hL hU hYp
    (fun u hu=>by
      have h := hGeom u hu
      exact ⟨(shooting_g_sign b H p.2.1 p.2.2.1 (G u) l hb hη' ⟨lt_trans hEll0 h.1,lt_trans h.2 hnb⟩
        ⟨hEll0,lt_trans h.1 (lt_trans h.2 hnb)⟩ hf).2.1.mpr h.1,lt_trans h.2 hnb⟩)
  refine ⟨hlim,?_⟩
  intro u hu
  exact ⟨(hGeom u hu).1,(hDer u hu).1,(hDer u hu).2⟩

end
end ViramelisIV
#print axioms ViramelisIV.full_graphN_continuousAt
#print axioms ViramelisIV.full_graphL_continuous
#print axioms ViramelisIV.joint_perturbed_graph_valid
