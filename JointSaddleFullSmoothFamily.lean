module
public import JointSaddleBoxGood
public import JointAncientEquilibriumFamily
public import JointAncientSmoothFull
public import JointAncientC1

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem joint_saddle_full_smooth_family_exists (q c η k : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hη : 0<η) (hk : k<shootingK0 (center q)) (hk1 : k<1)
    (hn : 0<shootingN (leftThreshold q) k ∧ shootingN (leftThreshold q) k<center q)
    (hg : 0<shootingG (center q) (height q) c η (shootingN (leftThreshold q) k)) :
    let b:=center q
    let H:=height q
    let n:=shootingN (leftThreshold q) k
    let y0:=1/(shootingSlope b k n+shootingG b H c η n)
    let α:=shootingSlope b k n/shootingG b H c η n+1
    let p0:ShootingFullParams:=(q,c,η,k)
    ∃ (ρ ε r L : ℝ) (Y : ShootingFullParams→ℝ→ℝ),
      0<ρ ∧ 0<ε ∧ ε<1 ∧ 0<r ∧ r<y0 ∧ 0≤L ∧ 0<α ∧
      (∀ z∈jointParameterBox p0 ρ ε (y0-r) (y0+r),ContDiffAt ℝ 2 jointSaddleField z) ∧
      (∀ z∈jointParameterBox p0 ρ ε (y0-r) (y0+r),jointPartialY jointSaddleField z.1 z.2.1 z.2.2≤ -(α/2)) ∧
      (∀ p∈closedBall p0 ρ,(∀ t≤0,Y p t∈Icc (y0-r) (y0+r)) ∧
        ∀ t<0,HasDerivAt (Y p) (jointSaddleField (p,ε*Real.exp t,Y p t)) t) ∧
      (∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q) ∧
      (∀ t<0,ContDiffOn ℝ 1 (fun p=>Y p t) (ball p0 ρ)) ∧
      ∀ p∈ball p0 ρ,∀ t<0,ContDiffAt ℝ (⊤:ℕ∞) (fun z:AncientPT=>Y z.1 z.2) (p,t) := by
  dsimp only
  let b:=center q
  let H:=height q
  let n:=shootingN (leftThreshold q) k
  let y0:=1/(shootingSlope b k n+shootingG b H c η n)
  let α:=shootingSlope b k n/shootingG b H c η n+1
  let p0:ShootingFullParams:=(q,c,η,k)
  obtain ⟨ρ,ε,r,hρ,hε,hε1,hr,hry,hα,hgood,hCD,hD,hwall,_⟩:=joint_saddle_common_box_good q c η k hq hq1 hη hk hk1 hn hg
  have hCD1 : ∀ z∈jointParameterBox p0 ρ ε (y0-r) (y0+r),ContDiffAt ℝ 1 jointSaddleField z :=
    fun z hz=>(hCD z hz).of_le (by norm_num)
  obtain ⟨Y,L,hL,hY,hLip⟩:=joint_box_ancient_family jointSaddleField p0 ρ ε (y0-r) (y0+r) (α/2) y0 hε
    (by linarith) (by linarith) ⟨by linarith,by linarith⟩ hCD1 hD hwall
  obtain ⟨Z,hZ⟩:=joint_ancient_equilibrium_family jointSaddleField p0 Y ρ ε (y0-r) (y0+r) (α/2) hε (by linarith) (by linarith) hCD1 hD hwall hY
  exact ⟨ρ,ε,r,L,Y,hρ,hε,hε1,hr,hry,hL,hα,hCD,hD,hY,hLip,
    joint_ancient_family_C1 jointSaddleField p0 Y ρ ε (y0-r) (y0+r) (α/2) L hε (by linarith) hL hCD hD hY hLip,
    fun p hp t ht=>joint_ancient_smooth_full p0 p ρ ε (y0-r) (y0+r) (α/2) t Y Z hp ht hε (by linarith) hCD1 hD hwall hgood hY hZ ⟨L,hL⟩ hLip⟩

end
end ViramelisIV
#print axioms ViramelisIV.joint_saddle_full_smooth_family_exists
