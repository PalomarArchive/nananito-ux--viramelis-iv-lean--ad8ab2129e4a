module
public import AncientCompactFixedGenericAt
public import JointAncientCompactAtFamily
public import SaddleTimeFixedMap
public import JointAncientSmoothTail0

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 1500000

theorem joint_ancient_smooth_full
    (p0 p : ShootingFullParams) (ρ ε a b β T : ℝ)
    (Y : ShootingFullParams→ℝ→ℝ) (Z : ShootingFullParams→ℝ)
    (hp : p∈ball p0 ρ) (hT : T<0) (hε : 0<ε) (hβ : 0<β)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 jointSaddleField z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY jointSaddleField z.1 z.2.1 z.2.2≤ -β)
    (hwall : ∀ q∈closedBall p0 ρ,∀ u∈Icc 0 ε,0<jointSaddleField (q,u,a) ∧ jointSaddleField (q,u,b)<0)
    (hgood : ∀ z∈jointParameterBox p0 ρ ε a b,scalarSaddleDenGood z)
    (hY : ∀ q∈closedBall p0 ρ,(∀ t≤0,Y q t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y q) (jointSaddleField (q,ε*Real.exp t,Y q t)) t)
    (hZ : ∀ q∈closedBall p0 ρ,Z q∈Ioo a b ∧ jointSaddleField (q,0,Z q)=0 ∧ Tendsto (Y q) atBot (𝓝 (Z q)))
    (L:ℝ≥0)
    (hLip : ∀ q∈closedBall p0 ρ,∀ q'∈closedBall p0 ρ,∀ t<0,|Y q t-Y q' t|≤L*dist q q') :
    ContDiffAt ℝ (⊤:ℕ∞) (fun z:AncientPT=>Y z.1 z.2) (p,T) := by
  let z0:AncientPT:=(p,T)
  have hp' := ball_subset_closedBall hp
  have hz0 : z0∈ancientPTDomain p0 ρ := ⟨hp',hT⟩
  have hDomain : ancientPTDomain p0 ρ∈𝓝 z0 := by
    apply mem_of_superset ((isOpen_ball.prod isOpen_Iio).mem_nhds (show z0∈ball p0 ρ ×ˢ Iio (0:ℝ) from ⟨hp,hT⟩))
    exact fun z hz=>⟨ball_subset_closedBall hz.1,hz.2⟩
  have hYc : ∀ q∈closedBall p0 ρ,∀ t<0,ContinuousAt (Y q) t :=
    fun q hq t ht=>((hY q hq).2 t ht).continuousAt
  have hlim : ∀ q∈closedBall p0 ρ,Tendsto (Y q) atBot (𝓝 (Z q)) := fun q hq=>(hZ q hq).2.2
  have hu0 (t:ℝ) (ht:t<0) : ε*Real.exp t∈Icc 0 ε :=
    ⟨mul_nonneg hε.le (Real.exp_pos _).le,by nlinarith [Real.exp_le_one_iff.mpr ht.le]⟩
  have hins := ancient_strict_inside (fun t y=>jointSaddleField (p,ε*Real.exp t,y)) (Y p) a b
    (fun t ht=>(hY p hp').1 t ht.le) (hY p hp').2
    (fun t ht=>hwall p hp' _ (hu0 t ht))
  obtain ⟨δ,hδ,hZδ,hmargin⟩:=ancient_uniform_interior_margin (Y p) (Z p) a b T hT
    (hZ p hp').1 hins (hYc p hp') (hlim p hp')
  let W:=jointAncientCompactAtMap p0 ρ Y Z hYc hlim
  have hWeval (z:AncientPT) (hz:z∈ancientPTDomain p0 ρ) (v:SmoothUnitInterval) :
      W z v=ancientCompactifyAt (Y z.1) (Z z.1) z.2 v :=
    joint_ancient_compact_at_eval p0 ρ Y Z hYc hlim z hz v
  have hWp : ∀ v:SmoothUnitInterval,W z0 v∈Icc (a+δ) (b-δ) := by
    intro v
    rw [hWeval z0 hz0]
    change ancientCompactifyAt (Y p) (Z p) T v∈_
    unfold ancientCompactifyAt
    by_cases h : (v:ℝ)≤0
    · simpa only [ite_eq_left h] using hZδ
    · rw [ite_eq_right h]
      exact hmargin _ (by linarith [Real.log_nonpos v.2.1 v.2.2])
  have hWbox (z:AncientPT) (hz:z∈ancientPTDomain p0 ρ) : W z∈saddleFunctionBox a b := by
    intro v
    rw [hWeval z hz]
    exact ancient_compactify_at_box (Y z.1) (Z z.1) a b z.2 hz.2
      (fun t ht=>(hY z.1 hz.1).1 t ht.le) (Ioo_subset_Icc_self (hZ z.1 hz.1).1) v v.2
  have hden (z:AncientPT) (hz:z∈ancientPTDomain p0 ρ) (V:C(SmoothUnitInterval,ℝ))
      (hV:V∈saddleFunctionBox a b) :=
    physical_saddle_cm_good_denoms z.1 (saddleTimeU ε z.2) V (fun v=>hgood _ ⟨hz.1,saddle_time_u_mem ε z.2 hε hz.2 v,hV v⟩)
  obtain ⟨n,hβn,hDlow⟩:=joint_box_derivative_lower_nat_bound jointSaddleField p0 ρ ε a b β hCD
  let A:ℝ≥0:=⟨(n:ℝ)+1-β,sub_nonneg.mpr hβn⟩
  let K:ℝ≥0:=A/(n+1:ℝ≥0)
  have hK : (K:ℝ)<1 := by
    change ((n:ℝ)+1-β)/((n:ℝ)+1)<1
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hKlip : LipschitzOnWith K (fun V=>saddleTimeFixedMap n ε (z0,V)) (saddleFunctionBox a b) :=
    saddle_smooth_fixed_map_lipschitz n (saddleTimeU ε T) p a b A
      (fun V hV=>(hden z0 hz0 V hV).1) (fun V hV=>(hden z0 hz0 V hV).2.1)
      (fun V hV=>(hden z0 hz0 V hV).2.2)
      (saddle_shifted_field_box_lipschitz p0 p ρ ε a b β (saddleTimeU ε T) n hp' (saddle_time_u_mem ε T hε hT) hβn hCD hD hDlow)
  obtain ⟨B,hB,hTime⟩:=joint_ancient_time_lipschitz jointSaddleField p0 Y ρ ε a b hε
    (fun z hz=>(hCD z hz).continuousAt) hY
  have hWc : ContinuousAt W z0 :=
    (joint_ancient_compact_at_lipschitz p0 ρ Y Z hYc hlim L ⟨B,hB⟩ hLip hTime).continuousOn.continuousAt hDomain
  have hfix : ∀ᶠ z in 𝓝 z0,saddleTimeFixedMap n ε (z,W z)=W z := by
    filter_upwards [hDomain] with z hz
    let u:=saddleTimeU ε z.2
    let F:=physicalSaddleCMLift u (z.1,W z)
    obtain ⟨hs,hg,hf⟩:=hden z hz (W z) (hWbox z hz)
    have heval (v:SmoothUnitInterval) : F v=jointSaddleField (z.1,ε*Real.exp z.2*v.val,W z v) :=
      physical_saddle_cm_eval u (z.1,W z) hs hg hf v
    exact ancient_compact_fixed_generic_at (fun v y=>jointSaddleField (z.1,v,y)) (Y z.1) (Z z.1)
      ε z.2 hz.2 n (W z) F (hY z.1 hz.1).2 (hZ z.1 hz.1).2.1 (hWeval z hz) heval
  have hh := hgood (p,saddleTimeU ε T ⟨0,by norm_num⟩,W z0 ⟨0,by norm_num⟩)
      ⟨hp',saddle_time_u_mem ε T hε hT _,hWbox z0 hz0 _⟩
  have hG := saddle_time_fixed_map_smooth n ε (z0,W z0) hh.1 hh.2.1
    (hden z0 hz0 (W z0) (hWbox z0 hz0)).1 (hden z0 hz0 (W z0) (hWbox z0 hz0)).2.1
    (hden z0 hz0 (W z0) (hWbox z0 hz0)).2.2
  have hWs := smooth_parameter_fixed_point_of_local_lipschitz (saddleTimeFixedMap n ε) W z0 hG hWc K hK
    (saddleFunctionBox a b) (saddle_function_box_mem_nhds (W z0) a b δ hδ hWp) hKlip hfix
  let v : SmoothUnitInterval:=⟨1,by norm_num⟩
  have hE : ContDiffAt ℝ (⊤:ℕ∞) (fun z=>W z v) z0 :=
    ((saddleUnitEvalCLM v).contDiff.contDiffAt).comp z0 hWs
  have he : (fun z:AncientPT=>Y z.1 z.2)=ᶠ[𝓝 z0] (fun z=>W z v) := by
    filter_upwards [hDomain] with z hz
    rw [hWeval z hz]
    change Y z.1 z.2=ancientCompactifyAt (Y z.1) (Z z.1) z.2 1
    simp [ancientCompactifyAt]
  exact hE.congr_of_eventuallyEq he

end
end ViramelisIV
#print axioms ViramelisIV.joint_ancient_smooth_full
