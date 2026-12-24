module
public import JointFullPhysicalFamily
public import JointFiniteC1

@[expose] public section

open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem joint_full_shooting_physical_family_C1 (q c η k A N T : ℝ) (x m : ℝ→ℝ)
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
      ∀ t∈Icc 0 T,ContDiffOn ℝ 1 (fun p=>Y p t) (ball p0 r) := by
  dsimp only
  let p0:ShootingFullParams:=(q,c,η,k)
  let S:= Icc (0:ℝ) 1 ×ˢ Icc A N
  obtain ⟨Y,r,L,hr,hL,hCD,hI,hmatch,hinit,hphys,hLip⟩:=joint_full_shooting_physical_family q c η k A N T x m hA hgood hT hstart hstate hxd hmd
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcv : Convex ℝ S := (convex_Icc 0 1).prod (convex_Icc A N)
  have hy : ∀ p∈closedBall p0 r,∀ t∈Icc 0 T,Y p t∈S ∧ HasDerivAt (Y p) (jointFullShootingField (p,Y p t)) t := by
    intro p hp t ht
    have hh := hphys p hp t ht
    exact ⟨⟨Ioo_subset_Icc_self hh.1.1,Ioo_subset_Icc_self hh.1.2⟩,hh.2⟩
  have hL' : ∀ p∈closedBall p0 r,∀ v∈closedBall p0 r,∀ t∈Icc 0 T,‖Y p t-Y v t‖≤L*dist p v :=
    fun p hp v hv t ht=>by rw [←dist_eq_norm]; exact hLip p hp v hv t ht
  exact ⟨Y,r,L,hr,hL,hCD,hI,hmatch,hinit,hphys,hLip,joint_finite_family_C1 jointFullShootingField jointFullShootingInitial p0 Y S r T L
    hc hcv hT hL hCD hy hL' hI hinit⟩

end
end ViramelisIV
#print axioms ViramelisIV.joint_full_shooting_physical_family_C1
