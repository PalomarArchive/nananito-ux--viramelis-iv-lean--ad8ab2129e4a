module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JointClampPhysical

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

def jointFullShootingGood (A N : ℝ) (p : ShootingFullParams) : Prop :=
  0<center p.1 ∧ center p.1<1 ∧ 0<p.2.2.1 ∧ N<center p.1 ∧ leftThreshold p.1<center p.1 ∧ A<N

theorem jointFull_good_local (A N : ℝ) (p0 : ShootingFullParams) (h0 : jointFullShootingGood A N p0) :
    ∃ ρ>0,∀ p∈closedBall p0 ρ,jointFullShootingGood A N p := by
  let b:=fun p:ShootingFullParams=>center p.1
  let a:=fun p:ShootingFullParams=>leftThreshold p.1
  let η:=fun p:ShootingFullParams=>p.2.2.1
  have hb : Continuous b := by unfold b center; fun_prop
  have ha : Continuous a := by unfold a leftThreshold; fun_prop
  have hη : Continuous η := by unfold η; fun_prop
  have h1 : ∀ᶠ p in 𝓝 p0,0<b p := hb.continuousAt (Ioi_mem_nhds h0.1)
  have h2 : ∀ᶠ p in 𝓝 p0,b p<1 := hb.continuousAt (Iio_mem_nhds h0.2.1)
  have h3 : ∀ᶠ p in 𝓝 p0,0<η p := hη.continuousAt (Ioi_mem_nhds h0.2.2.1)
  have h4 : ∀ᶠ p in 𝓝 p0,N<b p := hb.continuousAt (Ioi_mem_nhds h0.2.2.2.1)
  have h5 : ∀ᶠ p in 𝓝 p0,0<b p-a p := (hb.sub ha).continuousAt (Ioi_mem_nhds (sub_pos.mpr h0.2.2.2.2.1))
  have hg : ∀ᶠ p in 𝓝 p0,jointFullShootingGood A N p := by
    filter_upwards [h1,h2,h3,h4,h5] with p hp1 hp2 hp3 hp4 hp5
    exact ⟨hp1,hp2,hp3,hp4,sub_pos.mp hp5,h0.2.2.2.2.2⟩
  obtain ⟨δ,hδ,hd⟩:=Metric.mem_nhds_iff.mp hg
  refine ⟨δ/2,by positivity,?_⟩
  intro p hp
  apply hd
  exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hp) (by linarith))

theorem joint_full_shooting_physical_family (q c η k A N T : ℝ) (x m : ℝ→ℝ)
    (hA : 0<A) (hgood : jointFullShootingGood A N (q,c,η,k)) (hT : 0<T)
    (hstart : x 0=shootingF (center q) k (leftThreshold q) ∧ m 0=leftThreshold q)
    (hstate : ∀ t∈Icc 0 T,(x t,m t)∈Ioo (0:ℝ) 1 ×ˢ Ioo A N)
    (hxd : ∀ t∈Icc 0 T,HasDerivAt x (X (x t)*shootingG (center q) (height q) c η (m t)) t)
    (hmd : ∀ t∈Icc 0 T,HasDerivAt m (shootingF (center q) k (m t)-x t) t) :
    let p0:ShootingFullParams:=(q,c,η,k)
    ∃ (Y : ShootingFullParams→ℝ→(ℝ×ℝ)) (r L : ℝ),0<r ∧ 0≤L ∧
      (∀ z∈closedBall p0 r ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc A N),ContDiffAt ℝ 2 jointFullShootingField z) ∧
      (∀ p∈closedBall p0 r,ContDiffAt ℝ 2 jointFullShootingInitial p) ∧
      (∀ t∈Icc 0 T,Y p0 t=(x t,m t)) ∧
      (∀ p∈closedBall p0 r,Y p 0=jointFullShootingInitial p) ∧
      (∀ p∈closedBall p0 r,∀ t∈Icc 0 T,Y p t∈Ioo (0:ℝ) 1 ×ˢ Ioo A N ∧
        HasDerivAt (Y p) (jointFullShootingField (p,Y p t)) t) ∧
      ∀ p∈closedBall p0 r,∀ v∈closedBall p0 r,∀ t∈Icc 0 T,dist (Y p t) (Y v t)≤L*dist p v := by
  dsimp only
  let p0:ShootingFullParams:=(q,c,η,k)
  obtain ⟨ρ,hρ,hg⟩:=jointFull_good_local A N p0 hgood
  have hCD : ∀ z∈closedBall p0 ρ ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc A N),ContDiffAt ℝ 2 jointFullShootingField z := by
    intro z hz
    have hh:=hg z.1 hz.1
    exact (joint_full_shooting_field_smooth z ⟨hh.1,hh.2.1⟩ hh.2.2.1
      ⟨lt_of_lt_of_le hA hz.2.2.1,lt_of_le_of_lt hz.2.2.2 hh.2.2.2.1⟩).of_le (by norm_num)
  have hI : ∀ p∈closedBall p0 ρ,ContDiffAt ℝ 2 jointFullShootingInitial p := by
    intro p hp
    have hh:=hg p hp
    exact (joint_full_shooting_initial_smooth p hh.1 hh.2.2.2.2.1).of_le (by norm_num)
  let W:=fun t=>(x t,m t)
  have hW0 : W 0=jointFullShootingInitial p0 := by
    simp [W,p0,jointFullShootingInitial,hstart.1,hstart.2]
  have hW : ∀ t∈Icc 0 T,W t∈Ioo (0:ℝ) 1 ×ˢ Ioo A N ∧ HasDerivAt W (jointFullShootingField (p0,W t)) t :=
    fun t ht=>⟨hstate t ht,(hxd t ht).prodMk (hmd t ht)⟩
  obtain ⟨Y,r,L,hr,hrρ,hL,hmatch,hinit,hphys,hLip⟩:=joint_clamp_shrink_to_physical jointFullShootingField jointFullShootingInitial
    p0 W ρ A N T hρ hgood.2.2.2.2.2 hT (fun z hz=>(hCD z hz).of_le (by norm_num)) (fun p hp=>(hI p hp).of_le (by norm_num)) hW0 hW
  have hsub : closedBall p0 r⊆closedBall p0 ρ := closedBall_subset_closedBall hrρ
  exact ⟨Y,r,L,hr,hL,(fun z hz=>hCD z ⟨hsub hz.1,hz.2⟩),(fun p hp=>hI p (hsub hp)),hmatch,hinit,hphys,hLip⟩

end
end ViramelisIV
#print axioms ViramelisIV.jointFull_good_local
#print axioms ViramelisIV.joint_full_shooting_physical_family
