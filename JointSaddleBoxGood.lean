module
public import SaddleGoodDenominatorsFast
public import JointContractingBox

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem joint_saddle_common_box_good (q c η k : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hη : 0<η) (hk : k<shootingK0 (center q)) (hk1 : k<1)
    (hn : 0<shootingN (leftThreshold q) k ∧ shootingN (leftThreshold q) k<center q)
    (hg : 0<shootingG (center q) (height q) c η (shootingN (leftThreshold q) k)) :
    let b:=center q
    let H:=height q
    let n:=shootingN (leftThreshold q) k
    let y0:=1/(shootingSlope b k n+shootingG b H c η n)
    let α:=shootingSlope b k n/shootingG b H c η n+1
    let p0:ShootingFullParams:=(q,c,η,k)
    ∃ ρ ε r,0<ρ ∧ 0<ε ∧ ε<1 ∧ 0<r ∧ r<y0 ∧ 0<α ∧
      (∀ z∈jointParameterBox p0 ρ ε (y0-r) (y0+r),scalarSaddleDenGood z) ∧
      (∀ z∈jointParameterBox p0 ρ ε (y0-r) (y0+r),ContDiffAt ℝ 2 jointSaddleField z) ∧
      (∀ z∈jointParameterBox p0 ρ ε (y0-r) (y0+r),jointPartialY jointSaddleField z.1 z.2.1 z.2.2≤ -(α/2)) ∧
      (∀ p∈Metric.closedBall p0 ρ,∀ u∈Icc 0 ε,0<jointSaddleField (p,u,y0-r) ∧ jointSaddleField (p,u,y0+r)<0) ∧
      ∀ p∈Metric.closedBall p0 ρ,∀ u∈Icc 0 ε,∀ y∈Icc (y0-r) (y0+r),∀ z∈Icc (y0-r) (y0+r),
        (y-z)*(jointSaddleField (p,u,y)-jointSaddleField (p,u,z))≤ -(α/2)*(y-z)^2 := by
  dsimp only
  let b:=center q
  let H:=height q
  let n:=shootingN (leftThreshold q) k
  let y0:=1/(shootingSlope b k n+shootingG b H c η n)
  let α:=shootingSlope b k n/shootingG b H c η n+1
  let p0:ShootingFullParams:=(q,c,η,k)
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have hS : 0<shootingSlope b k n := by unfold shootingSlope; exact div_pos (mul_pos (sub_pos.mpr hk) hb.1) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn.2.ne'))
  have hy0 : 0<y0 := div_pos zero_lt_one (add_pos hS hg)
  have hα : 0<α := by unfold α; linarith [div_pos hS hg]
  have hCDsmooth : ContDiffAt ℝ (⊤ : ℕ∞) jointSaddleField (p0,0,y0) := joint_saddle_base_smooth q c η k y0 hq hq1 hη hk1 hn hg
  -- finite-order openness alone is insufficient for C∞, use nonzero rational denominators directly on a neighborhood.
  have hCD1 : ContDiffAt ℝ 1 jointSaddleField (p0,0,y0) := hCDsmooth.of_le (by norm_num)
  have hCD2 : ContDiffAt ℝ 2 jointSaddleField (p0,0,y0) := hCDsmooth.of_le (by norm_num)
  have hgood := scalar_saddle_den_good_near_base p0 y0 hq hq1 hη hk1 hn hg
  obtain ⟨d,hd,hball⟩:=Metric.mem_nhds_iff.mp ((hCD2.eventually (by norm_num)).and hgood)
  have hbase (u y : ℝ) : jointSaddleField (p0,u,y)=saddleRegularField b n H c k η u y := rfl
  have hF0 : ∀ y,|y-y0|<d → jointSaddleField (p0,0,y)= -α*(y-y0) := by
    intro y _
    rw [hbase,saddle_regular_zero_coordinate]
    unfold α y0
    have hg' : 0<shootingG b H c η n := hg
    field_simp [hg'.ne',(add_pos hS hg').ne']
    ring
  have hD0 : jointPartialY jointSaddleField p0 0 y0= -α := by
    have hh := joint_height_derivative jointSaddleField p0 0 y0 hCD1
    have he : (fun y=>jointSaddleField (p0,0,y))=saddleRegularField b n H c k η 0 := by funext y; exact hbase 0 y
    rw [he] at hh
    have hden : saddleDenominator b n H c η 0 y0≠0 := by unfold saddleDenominator; simpa using hg.ne'
    have h := (saddle_regular_field_derivative_y b n H c k η 0 y0 hb hn.2
      (by simpa only [zero_mul,sub_zero] using hn) hη hden).unique hh
    rw [saddle_regular_D_zero_coordinate b n H c k η y0 hg.ne'] at h
    unfold α
    linarith
  obtain ⟨ρ,ε,r,hρ,hε,hε1,hr,hry,hsub,hD,hwall,hcon⟩ :=
    joint_common_contracting_box jointSaddleField p0 y0 α d hy0 hα hd (fun z hz=>by
      have hh : ContDiffAt ℝ 2 jointSaddleField z := (hball hz).1
      exact hh.of_le (by norm_num)) hF0 hD0
  exact ⟨ρ,ε,r,hρ,hε,hε1,hr,hry,hα,(fun z hz=>(hball (hsub hz)).2),(fun z hz=>(hball (hsub hz)).1),hD,hwall,hcon⟩

end
end ViramelisIV
#print axioms ViramelisIV.joint_saddle_common_box_good
