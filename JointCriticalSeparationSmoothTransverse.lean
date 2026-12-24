module
public import JointKCFiniteVariations
public import ShootingTailMonotone
public import JointCriticalSeparationSmoothGeom

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 1500000

theorem joint_critical_local_separation_smooth_transverse_geometry (q c η k Ik Ic : ℝ) (x m E : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hη : 0<η) (hk : k<shootingK0 (center q)) (hk1 : k<1)
    (ha : 0<leftThreshold q ∧ leftThreshold q<rootL q c)
    (hl : rootL q c<shootingN (leftThreshold q) k ∧ shootingN (leftThreshold q) k<center q)
    (hf : activeF (center q) (height q) c (rootL q c)=0)
    (hFn : shootingF (center q) k (shootingN (leftThreshold q) k)=1)
    (hcx : Continuous x) (hcm : Continuous m)
    (hstart : x 0=shootingF (center q) k (leftThreshold q) ∧ m 0=leftThreshold q)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc (leftThreshold q) (shootingN (leftThreshold q) k))
    (hxd : ∀ t≥0,HasDerivAt x (X (x t)*shootingG (center q) (height q) c η (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (shootingW (center q) k x m t) t)
    (hw : ∀ t>0,0<shootingW (center q) k x m t)
    (hxlim : Tendsto x atTop (𝓝 1)) (hmlim : Tendsto m atTop (𝓝 (shootingN (leftThreshold q) k)))
    (hEpos : ∀ t,0<E t)
    (hEd : ∀ t≥0,HasDerivAt E (-E t*shootingSlope (center q) k (m t)) t)
    (hElim : Tendsto E atTop (𝓝 0))
    (hIf : ∀ t≥0,IntervalIntegrable (fun u=>E u*shootingH (center q) (m u)*shootingG (center q) (height q) c η (m u)) volume 0 t)
    (hIg : ∀ t≥0,IntervalIntegrable (fun u=>E u*(shootingF (center q) k (m u)-x u)/(η*M (m u)*(center q-m u))) volume 0 t)
    (hIk : Tendsto (fun t=>∫ u in 0..t,E u*shootingH (center q) (m u)*shootingG (center q) (height q) c η (m u)) atTop (𝓝 Ik))
    (hIc : Tendsto (fun t=>∫ u in 0..t,E u*(shootingF (center q) k (m u)-x u)/(η*M (m u)*(center q-m u))) atTop (𝓝 Ic))
    (hIkpos : 0<Ik) :
    let p0:ShootingFullParams:=(q,c,η,k)
    let n:=shootingN (leftThreshold q) k
    let y0:=1/(shootingSlope (center q) k n+shootingG (center q) (height q) c η n)
    let α:=shootingSlope (center q) k n/shootingG (center q) (height q) c η n+1
    ∃ (Y : ShootingFullParams→ℝ→ℝ) (W : ShootingFullParams→ℝ→(ℝ×ℝ)) (ε S ρ r L R K A N : ℝ),
      0<ε ∧ ε<1 ∧ 0<S ∧ 0<ρ ∧ 0<r ∧ r<y0 ∧ 0≤L ∧ 0<α ∧ 0<R ∧ 0≤K ∧ 0<A ∧ A<leftThreshold q ∧ n<N ∧ N<center q ∧
      (∀ z∈jointParameterBox p0 ρ ε (y0-r) (y0+r),ContDiffAt ℝ 2 jointSaddleField z) ∧
      (∀ z∈jointParameterBox p0 ρ ε (y0-r) (y0+r),jointPartialY jointSaddleField z.1 z.2.1 z.2.2≤ -(α/2)) ∧
      (∀ p∈closedBall p0 ρ,(∀ t≤0,Y p t∈Icc (y0-r) (y0+r)) ∧
        ∀ t<0,HasDerivAt (Y p) (jointSaddleField (p,ε*Real.exp t,Y p t)) t) ∧
      (∀ p∈closedBall p0 ρ,∀ q∈closedBall p0 ρ,∀ t<0,|Y p t-Y q t|≤L*dist p q) ∧
      (∀ p∈closedBall p0 R,W p 0=jointFullShootingInitial p) ∧
      (∀ p∈closedBall p0 R,∀ t∈Icc 0 S,W p t∈Ioo (0:ℝ) 1 ×ˢ Ioo A N ∧
        HasDerivAt (W p) (jointFullShootingField (p,W p t)) t) ∧
      (∀ p∈closedBall p0 R,∀ v∈closedBall p0 R,∀ t∈Icc 0 S,dist (W p t) (W v t)≤K*dist p v) ∧
      (∀ t∈Icc 0 S,W p0 t=(x t,m t)) ∧
      (∀ t≥S,(n-m t)/(1-x t)=Y p0 (Real.log ((1-x t)/ε))) ∧
      0<1-x S ∧ 1-x S<ε ∧ 1-x S<(n-rootL q c)/(4*(y0+r)) ∧ rootL q c<m S ∧
      jointFullSeparation Y (fun p=>W p S) ε p0=0 ∧ ContDiffAt ℝ (⊤:ℕ∞) (jointFullSeparation Y (fun p=>W p S) ε) p0 ∧
      HasDerivAt (fun j=>jointFullSeparation Y (fun p=>W p S) ε (q,c,η,j)) (Ik/(E S*shootingG (center q) (height q) c η (m S))) k ∧
      0<deriv (fun j=>jointFullSeparation Y (fun p=>W p S) ε (q,c,η,j)) k := by
  dsimp only
  let a:=leftThreshold q
  let b:=center q
  let l:=rootL q c
  let H:=height q
  let n:=shootingN a k
  let p0:ShootingFullParams:=(q,c,η,k)
  let y0:=1/(shootingSlope b k n+shootingG b H c η n)
  let α:=shootingSlope b k n/shootingG b H c η n+1
  have hb : 0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have hab : 2*b=1+a := by unfold b a center leftThreshold; ring
  obtain ⟨Y,W,ε,S,ρ,r,L,R,K,A,N,hε,hε1,hS,hρ,hr,hry,hL,hα,hR,hK,hA,hAa,hnN,hNb,hCD,hD,hY,hLip,hinit,hphys,hWL,hmatchW,hmatch,hU0,hUε,hUtiny,hmS,hJ0,hJc⟩:=
    joint_critical_local_separation_smooth_geometry_data q c η k x m hq hq1 hη hk hk1 ha hl hf hFn hcx hcm hstart hstate hxd hmd hw hxlim hmlim
  have hCD1 : ∀ z∈jointParameterBox p0 ρ ε (y0-r) (y0+r),ContDiffAt ℝ 1 jointSaddleField z :=
    fun z hz=>(hCD z hz).of_le (by norm_num)
  let F:=saddleFamilyField a b H c k η 1 0
  let Y1:=fun p=>Y (fullKCLine q c η k 1 0 p)
  let Z1:=fun p=>W (fullKCLine q c η k 1 0 p)
  obtain ⟨δ,hδ,C,hC,V,B,hB,hFCD,hY1,hL1,hVB,hVp,hVd⟩:=
    joint_kc_saddle_variations q c η k 1 0 ρ ε (y0-r) (y0+r) (α/2) L Y hρ hε (by linarith) hL hCD1 hD hY hLip
  obtain ⟨U,hUinit,hUc,hUp,hUd⟩:=joint_kc_finite_variations q c η k 1 0 R A N S K W hb hη hA hNb hR hS hK hinit hphys hWL
  have hzero : fullKCLine q c η k 1 0 0=p0 := by simp [fullKCLine,p0]
  have hYzero : Y1 0=Y p0 := by unfold Y1; rw [hzero]
  have hZzero : Z1 0=W p0 := by unfold Z1; rw [hzero]
  have hmon:=shooting_tail_monotone_bounds x m a b l H c k η S ε hb ha hl hη hf hS hstate hxd hmd hw hmS hUε
  have hmatch1 : ∀ t≥S,1-x t<ε ∧ 0<shootingG b H c η (m t) ∧
        (shootingN a k-m t)/(1-x t)=Y1 0 (Real.log ((1-x t)/ε)) ∧
        ContDiffAt ℝ 1 F (0,1-x t,Y1 0 (Real.log ((1-x t)/ε))) := by
    intro t ht
    have hh:=hmon t ht
    have ht0:=hS.le.trans ht
    have hu : 0<1-x t := sub_pos.mpr (hstate t ht0).1.2
    have hlog : Real.log ((1-x t)/ε)<0 := Real.log_neg (div_pos hu hε) ((div_lt_iff₀ hε).mpr (by simpa using hh.1))
    have hp0 : p0∈closedBall p0 ρ := mem_closedBall_self hρ.le
    refine ⟨hh.1,hh.2.2,?_,?_⟩
    · rw [hYzero]
      exact hmatch t ht
    · rw [hYzero]
      exact hFCD (0,1-x t,Y p0 (Real.log ((1-x t)/ε))) ⟨⟨by linarith,hδ.le⟩,⟨hu.le,hh.1.le⟩,(hY p0 hp0).1 _ hlog.le⟩
  have hY1' : ∀ p,|p|<δ → ∀ t<0,HasDerivAt (Y1 p) (F (p,ε*Real.exp t,Y1 p t)) t :=
    fun p hp t ht=>(hY1 p (Ioo_subset_Icc_self (abs_lt.mp hp))).2 t ht
  have hL1' : ∀ p,|p|<δ → ∀ t<0,|Y1 p t-Y1 0 t|≤C*|p| := by
    intro p hp t ht
    have hh:=hL1 p (Ioo_subset_Icc_self (abs_lt.mp hp)) 0 ⟨by linarith,hδ.le⟩ t ht
    simpa only [sub_zero] using hh
  have hbase : ∀ t∈Icc 0 S,Z1 0 t=(x t,m t) := by rw [hZzero]; exact hmatchW
  have hUd' : ∀ t∈Ioo 0 S,HasDerivAt U ((fderiv ℝ (paramShooting b H c k η 1 0) (0,(x t,m t))) (1,U t)) t := by
    intro t ht
    have hh:=hUd t ht
    change HasDerivAt U ((fderiv ℝ (paramShooting b H c k η 1 0) (0,Z1 0 t)) (1,U t)) t at hh
    rw [hbase t (Ioo_subset_Icc_self ht)] at hh
    exact hh
  obtain ⟨_,hJd⟩:=shooting_given_variations_separation_derivative Z1 Y1 V U x m E a b l H c k η 1 0 Ik Ic S ε δ C
    hb ha hl hab hk1 hη hS hε hδ hC hcx hcm hstart hstate hxd hmd hEpos hEd hElim hxlim hmlim hw hIf hIg hIk hIc
    hY1' hL1' hVp hVd ⟨B,hB,hVB⟩ hmatch1 hbase hUinit hUc hUp hUd'
  let J:=jointFullSeparation Y (fun p=>W p S) ε
  have hJd' : HasDerivAt (fun p=>J (q,c,η,k+p)) (Ik/(E S*shootingG b H c η (m S))) 0 := by
    have he : (fun p=>shootingN a (k+1*p)-(1-(Z1 p S).1)*Y1 p (Real.log ((1-(Z1 p S).1)/ε))-(Z1 p S).2)=(fun p=>J (q,c,η,k+p)) := by
      funext p
      simp [Z1,Y1,J,jointFullSeparation,fullKCLine,a]
    rw [he] at hJd
    simpa only [one_mul,zero_mul,sub_zero] using hJd
  have hJk : HasDerivAt (fun j=>J (q,c,η,j)) (Ik/(E S*shootingG b H c η (m S))) k := by
    have hh0 : HasDerivAt (fun p=>J (q,c,η,k+p)) (Ik/(E S*shootingG b H c η (m S))) (k-k) := by simpa only [sub_self] using hJd'
    have hsub : HasDerivAt (fun j:ℝ=>j-k) 1 k := (hasDerivAt_id k).sub_const k
    have hh:=hJd'.comp_of_eq k hsub (by simp)
    convert hh using 1
    · funext j
      simp [Function.comp_apply]
    · ring
  have hpos : 0<deriv (fun j=>J (q,c,η,j)) k := by
    rw [hJk.deriv]
    exact div_pos hIkpos (mul_pos (hEpos S) (hmon S le_rfl).2.2)
  exact ⟨Y,W,ε,S,ρ,r,L,R,K,A,N,hε,hε1,hS,hρ,hr,hry,hL,hα,hR,hK,hA,hAa,hnN,hNb,hCD,hD,hY,hLip,hinit,hphys,hWL,hmatchW,hmatch,hU0,hUε,hUtiny,hmS,hJ0,hJc,hJk,hpos⟩

end
end ViramelisIV
#print axioms ViramelisIV.joint_critical_local_separation_smooth_transverse_geometry
