module
public import JointFullSeparationC1
public import SaddleConnectionMatches

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem joint_critical_local_separation_geometry_data (q c η k : ℝ) (x m : ℝ→ℝ)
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
    (hxlim : Tendsto x atTop (𝓝 1)) (hmlim : Tendsto m atTop (𝓝 (shootingN (leftThreshold q) k))) :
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
      jointFullSeparation Y (fun p=>W p S) ε p0=0 ∧ ContDiffAt ℝ 1 (jointFullSeparation Y (fun p=>W p S) ε) p0 := by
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
  have hn : 0<n ∧ n<b := ⟨by linarith [ha.1,ha.2,hl.1],hl.2⟩
  have hg : 0<shootingG b H c η n :=
    (shooting_g_sign b H c η n l hb hη hn ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩ hf).2.1.mpr hl.1
  obtain ⟨ρ,ε,r,L,Y,hρ,hε,hε1,hr,hry,hL,hα,hCD,hD,hY,hLip,_⟩:=joint_saddle_C1_family_exists q c η k hq hq1 hη hk hk1 hn hg
  have hp0 : p0∈closedBall p0 ρ := mem_closedBall_self hρ.le
  have hp0b : p0∈ball p0 ρ := mem_ball_self hρ
  have hCD1 : ∀ z∈jointParameterBox p0 ρ ε (y0-r) (y0+r),ContDiffAt ℝ 1 jointSaddleField z :=
    fun z hz=>(hCD z hz).of_le (by norm_num)
  have hc := joint_box_contraction jointSaddleField p0 ρ ε (y0-r) (y0+r) (α/2) hCD1 hD
  have hY0 : ∀ t<0,HasDerivAt (Y p0) (saddleRegularField b n H c k η (ε*Real.exp t) (Y p0 t)) t := (hY p0 hp0).2
  have hc0 : ∀ u∈Icc 0 ε,∀ y∈Icc (y0-r) (y0+r),∀ z∈Icc (y0-r) (y0+r),
    (y-z)*(saddleRegularField b n H c k η u y-saddleRegularField b n H c k η u z)≤ -(α/2)*(y-z)^2 :=
    fun u hu y hy z hz=>hc p0 hp0 u hu y hy z hz
  obtain ⟨S,hS,hmatch⟩:=saddle_ancient_matches_connection x m (Y p0) a b l n H c k η ε r hb ha hl hk hη hf hFn hε hr
    hcx hcm hstate hxd hmd hw hxlim hmlim (hY p0 hp0).1 hY0 (α/2) (by linarith) hc0
  have huL : Tendsto (fun t=>1-x t) atTop (𝓝 0) := by simpa only [sub_self] using hxlim.const_sub 1
  obtain ⟨S0,hS0⟩:=eventually_atTop.mp (huL (Iio_mem_nhds hε))
  have htiny : 0<(n-l)/(4*(y0+r)) := div_pos (sub_pos.mpr hl.1) (by have hy0 : 0<y0 := lt_trans hr hry; positivity)
  obtain ⟨S1,hS1⟩:=eventually_atTop.mp (huL (Iio_mem_nhds htiny))
  obtain ⟨S2,hS2⟩:=eventually_atTop.mp (hmlim (Ioi_mem_nhds hl.1))
  let s:=max S (max S0 (max S1 (max S2 1)))
  have hs : 0<s := by unfold s; exact lt_of_lt_of_le zero_lt_one (le_trans (le_max_right S2 1) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hsS : S≤s := le_max_left _ _
  have hs0 : S0≤s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs1 : S1≤s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hs2 : S2≤s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hu : 0<1-x s ∧ 1-x s<ε := ⟨sub_pos.mpr (hstate s hs.le).1.2,hS0 s hs0⟩
  let A:=a/2
  let N:=(n+b)/2
  have hA : 0<A := by unfold A; linarith [ha.1]
  have hgood : jointFullShootingGood A N p0 := ⟨hb.1,hb.2,hη,by unfold N; linarith [hn.2],by linarith [ha.2,hl.1,hl.2],by unfold A N; linarith [ha.2,hl.1,hl.2]⟩
  have hstate' : ∀ t∈Icc 0 s,(x t,m t)∈Ioo (0:ℝ) 1 ×ˢ Ioo A N := by
    intro t ht
    have hh:=hstate t ht.1
    exact ⟨hh.1,⟨by unfold A; linarith [ha.1,hh.2.1],by unfold N; linarith [hn.2,hh.2.2]⟩⟩
  obtain ⟨W,R,K,hR,hK,hCDW,hIW,hmatchW,hinit,hphys,hWL,hCW⟩:=joint_full_shooting_physical_family_C1 q c η k A N s x m hA hgood hs hstart hstate'
    (fun t ht=>hxd t ht.1) (fun t ht=>hmd t ht.1)
  let Z:=fun p=>W p s
  have hZ0 : Z p0=(x s,m s) := hmatchW s ⟨hs.le,le_rfl⟩
  have hZc : ContDiffAt ℝ 1 Z p0 := (hCW s ⟨hs.le,le_rfl⟩).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hYC := joint_ancient_product_C1 jointSaddleField p0 Y ρ ε (y0-r) (y0+r) (α/2) L hε (by linarith) hL hCD hD hY hLip
  have hJ0 : jointFullSeparation Y Z ε p0=0 := by
    unfold jointFullSeparation
    rw [hZ0]
    change n-(1-x s)*Y p0 (Real.log ((1-x s)/ε))-m s=0
    have he := (div_eq_iff hu.1.ne').mp (hmatch s hsS)
    linarith
  have hJc := joint_full_separation_C1 Y Z ε p0 p0 ρ hp0b hε (by rw [hZ0]; exact hu) hk1.ne hYC hZc
  exact ⟨Y,W,ε,s,ρ,r,L,R,K,A,N,hε,hε1,hs,hρ,hr,hry,hL,hα,hR,hK,hA,(by unfold A; linarith [ha.1]),(by unfold N; linarith [hn.2]),hgood.2.2.2.1,hCD,hD,hY,hLip,hinit,hphys,hWL,hmatchW,(fun t ht=>hmatch t (hsS.trans ht)),hu.1,hu.2,hS1 s hs1,hS2 s hs2,hJ0,hJc⟩

end
end ViramelisIV
#print axioms ViramelisIV.joint_critical_local_separation_geometry_data
