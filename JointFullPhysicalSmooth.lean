module
public import JointFullPhysicalFamily
public import ShootingFiniteFamilySmooth

@[expose] public section

open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem joint_full_shooting_physical_family_smooth (q c η k A N T : ℝ) (x m : ℝ→ℝ)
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
      (∀ p∈closedBall p0 r,∀ v∈closedBall p0 r,∀ t∈Icc 0 T,dist (Y p t) (Y v t)≤L*dist p v) ∧
      (∀ t∈Icc 0 T,ContDiffOn ℝ 1 (fun p=>Y p t) (ball p0 r)) ∧
      ∀ p∈ball p0 r,∀ t∈Icc 0 T,ContDiffAt ℝ (⊤:ℕ∞) (fun q=>Y q t) p := by
  dsimp only
  let p0:ShootingFullParams:=(q,c,η,k)
  let S:= Icc (0:ℝ) 1 ×ˢ Icc A N
  obtain ⟨Y,r,L,hr,hL,hCD,hI,hmatch,hinit,hphys,hLip⟩:=joint_full_shooting_physical_family q c η k A N T x m hA hgood hT hstart hstate hxd hmd
  obtain ⟨ρ,hρ,hg⟩:=jointFull_good_local A N p0 hgood
  let R:=min r ρ
  have hR : 0<R := lt_min hr hρ
  have hsub : closedBall p0 R⊆closedBall p0 r := closedBall_subset_closedBall (min_le_left _ _)
  have hsubρ : closedBall p0 R⊆closedBall p0 ρ := closedBall_subset_closedBall (min_le_right _ _)
  have hCD' : ∀ z∈closedBall p0 R ×ˢ S,ContDiffAt ℝ 2 jointFullShootingField z := fun z hz=>hCD z ⟨hsub hz.1,hz.2⟩
  have hgood' (p:ShootingFullParams) (hp:p∈closedBall p0 R) : 0<center p.1 ∧ center p.1<1 ∧ N<center p.1 ∧ 0<p.2.2.1 :=
    let h:=hg p (hsubρ hp); ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.1⟩
  have hphys' (p:ShootingFullParams) (hp:p∈closedBall p0 R) (t:ℝ) (ht:t∈Icc 0 T) :
      Y p t∈Ioo (0:ℝ) 1 ×ˢ Ioo A N ∧ HasDerivAt (Y p) (jointFullShootingField (p,Y p t)) t := hphys p (hsub hp) t ht
  have hLip' (p:ShootingFullParams) (hp:p∈closedBall p0 R) (v:ShootingFullParams) (hv:v∈closedBall p0 R) (t:ℝ) (ht:t∈Icc 0 T) :
      dist (Y p t) (Y v t)≤L*dist p v := hLip p (hsub hp) v (hsub hv) t ht
  have hInit (p:ShootingFullParams) (hp:p∈ball p0 R) : ContDiffAt ℝ (⊤:ℕ∞) (fun q=>Y q 0) p := by
    have hh := hg p (hsubρ (ball_subset_closedBall hp))
    apply (joint_full_shooting_initial_smooth p hh.1 hh.2.2.2.2.1).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    exact hinit q (hsub (ball_subset_closedBall hq))
  have hsmooth (p:ShootingFullParams) (hp:p∈ball p0 R) : ∀ t∈Icc 0 T,ContDiffAt ℝ (⊤:ℕ∞) (fun q=>Y q t) p :=
    shooting_finite_family_smooth p0 p R T A N ⟨L,hL⟩ Y hp hA hT.le (fun z hz=>(hCD' z hz).of_le (by norm_num))
      hgood' hphys' hLip' (hInit p hp)
  refine ⟨Y,R,L,hR,hL,hCD',(fun p hp=>hI p (hsub hp)),hmatch,(fun p hp=>hinit p (hsub hp)),hphys',hLip',?_,hsmooth⟩
  intro t ht p hp
  exact ((hsmooth p hp t ht).of_le (by norm_num)).contDiffWithinAt

end
end ViramelisIV
#print axioms ViramelisIV.joint_full_shooting_physical_family_smooth
