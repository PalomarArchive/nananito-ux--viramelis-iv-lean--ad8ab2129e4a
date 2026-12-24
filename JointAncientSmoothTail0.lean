module
public import AncientCompactFixedGeneric0
public import AncientInteriorMargin
public import SaddleGoodDenominatorsFast
public import JointSaddleBoxLipschitzFast

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 1000000

def saddleUnitEvalCLM (v:SmoothUnitInterval) : C(SmoothUnitInterval,ℝ)→L[ℝ] ℝ :=
  (show C(SmoothUnitInterval,ℝ)→ₗ[ℝ] ℝ from
    {toFun:=fun f=>f v,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}).mkContinuous 1
      (fun f=>by
        change ‖f v‖≤1*‖f‖
        simpa only [one_mul] using f.norm_coe_le_norm v)

theorem joint_ancient_smooth_tail
    (p0 p : ShootingFullParams) (ρ ε a b β : ℝ)
    (Y : ShootingFullParams→ℝ→ℝ) (Z : ShootingFullParams→ℝ)
    (hp : p∈ball p0 ρ) (hε : 0<ε) (hβ : 0<β)
    (hCD : ∀ z∈jointParameterBox p0 ρ ε a b,ContDiffAt ℝ 1 jointSaddleField z)
    (hD : ∀ z∈jointParameterBox p0 ρ ε a b,jointPartialY jointSaddleField z.1 z.2.1 z.2.2≤ -β)
    (hwall : ∀ q∈closedBall p0 ρ,∀ u∈Icc 0 ε,0<jointSaddleField (q,u,a) ∧ jointSaddleField (q,u,b)<0)
    (hgood : ∀ z∈jointParameterBox p0 ρ ε a b,scalarSaddleDenGood z)
    (hY : ∀ q∈closedBall p0 ρ,(∀ t≤0,Y q t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y q) (jointSaddleField (q,ε*Real.exp t,Y q t)) t)
    (hZ : ∀ q∈closedBall p0 ρ,Z q∈Ioo a b ∧ jointSaddleField (q,0,Z q)=0 ∧ Tendsto (Y q) atBot (𝓝 (Z q)))
    (L:ℝ≥0)
    (hLip : ∀ q∈closedBall p0 ρ,∀ q'∈closedBall p0 ρ,∀ t<0,|Y q t-Y q' t|≤L*dist q q') :
    ∀ t< -1,ContDiffAt ℝ (⊤:ℕ∞) (fun q=>Y q t) p := by
  have hp' := ball_subset_closedBall hp
  have hYc : ∀ q∈closedBall p0 ρ,∀ t<0,ContinuousAt (Y q) t :=
    fun q hq t ht=>((hY q hq).2 t ht).continuousAt
  have hlim : ∀ q∈closedBall p0 ρ,Tendsto (Y q) atBot (𝓝 (Z q)) := fun q hq=>(hZ q hq).2.2
  have hu0 (t:ℝ) (ht:t<0) : ε*Real.exp t∈Icc 0 ε :=
    ⟨mul_nonneg hε.le (Real.exp_pos _).le,by nlinarith [Real.exp_le_one_iff.mpr ht.le]⟩
  have hins := ancient_strict_inside (fun t y=>jointSaddleField (p,ε*Real.exp t,y)) (Y p) a b
    (fun t ht=>(hY p hp').1 t ht.le) (hY p hp').2
    (fun t ht=>hwall p hp' _ (hu0 t ht))
  obtain ⟨δ,hδ,hZδ,hmargin⟩:=ancient_uniform_interior_margin (Y p) (Z p) a b (-1) (by norm_num)
    (hZ p hp').1 hins (hYc p hp') (hlim p hp')
  let W:=jointAncientCompactMap p0 ρ 0 Y Z le_rfl hYc hlim
  let u:C(SmoothUnitInterval,ℝ):=⟨fun v=>ε*Real.exp (-1)*(v:ℝ),continuous_const.mul continuous_subtype_val⟩
  have hWeval (q:ShootingFullParams) (hq:q∈closedBall p0 ρ) (v:SmoothUnitInterval) :
      W q v=ancientCompactify (Y q) (Z q) v := by
    change jointAncientCompactMap p0 ρ 0 Y Z le_rfl hYc hlim q v=_
    rw [joint_ancient_compact_eval p0 ρ 0 Y Z le_rfl hYc hlim q hq]
    simp only [add_zero]
  have hWp : ∀ v:SmoothUnitInterval,W p v∈Icc (a+δ) (b-δ) := by
    intro v
    rw [hWeval p hp']
    unfold ancientCompactify
    by_cases h : (v:ℝ)≤0
    · simpa only [ite_eq_left h] using hZδ
    · rw [ite_eq_right h]
      exact hmargin _ (by linarith [Real.log_nonpos v.2.1 v.2.2])
  have hWbox (q:ShootingFullParams) (hq:q∈closedBall p0 ρ) : W q∈saddleFunctionBox a b :=
    joint_ancient_compact_in_box p0 ρ 0 Y Z le_rfl hYc hlim a b q hq
      (fun t ht=>(hY q hq).1 t ht.le) (Ioo_subset_Icc_self (hZ q hq).1)
  have hu (v:SmoothUnitInterval) : u v∈Icc 0 ε := by
    change ε*Real.exp (-1)*(v:ℝ)∈Icc 0 ε
    have he := Real.exp_le_one_iff.mpr (show (-1:ℝ)≤0 by norm_num)
    refine ⟨mul_nonneg (mul_nonneg hε.le (Real.exp_pos _).le) v.2.1,?_⟩
    calc
      _ ≤ ε*Real.exp (-1)*1 := mul_le_mul_of_nonneg_left v.2.2 (mul_nonneg hε.le (Real.exp_pos _).le)
      _ ≤ ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hε.le
  have hden (q:ShootingFullParams) (hq:q∈closedBall p0 ρ) (V:C(SmoothUnitInterval,ℝ))
      (hV:V∈saddleFunctionBox a b) := physical_saddle_cm_good_denoms q u V (fun v=>hgood _ ⟨hq,hu v,hV v⟩)
  obtain ⟨n,hβn,hDlow⟩:=joint_box_derivative_lower_nat_bound jointSaddleField p0 ρ ε a b β hCD
  let A:ℝ≥0:=⟨(n:ℝ)+1-β,sub_nonneg.mpr hβn⟩
  let K:ℝ≥0:=A/(n+1:ℝ≥0)
  have hK : (K:ℝ)<1 := by
    change ((n:ℝ)+1-β)/((n:ℝ)+1)<1
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hKlip : LipschitzOnWith K (fun V=>saddleSmoothFixedMap n u (p,V)) (saddleFunctionBox a b) :=
    saddle_smooth_fixed_map_lipschitz n u p a b A
      (fun V hV=>(hden p hp' V hV).1) (fun V hV=>(hden p hp' V hV).2.1)
      (fun V hV=>(hden p hp' V hV).2.2)
      (saddle_shifted_field_box_lipschitz p0 p ρ ε a b β u n hp' hu hβn hCD hD hDlow)
  have hWc : ContinuousAt W p :=
    (joint_ancient_compact_lipschitz p0 ρ 0 Y Z le_rfl hYc hlim L hLip).continuousOn.continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall)
  have hfix : ∀ᶠ q in 𝓝 p,saddleSmoothFixedMap n u (q,W q)=W q := by
    filter_upwards [mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall] with q hq
    let F:=physicalSaddleCMLift u (q,W q)
    obtain ⟨hs,hg,hf⟩:=hden q hq (W q) (hWbox q hq)
    have heval (v:SmoothUnitInterval) : F v=jointSaddleField (q,ε*Real.exp (-1)*v.val,W q v) :=
      physical_saddle_cm_eval u (q,W q) hs hg hf v
    exact ancient_compact_fixed_generic (fun v y=>jointSaddleField (q,v,y)) (Y q) (Z q) ε n (W q) F (hY q hq).2 (hZ q hq).2.1 (hWeval q hq) heval
  have hh := hgood (p,u ⟨0,by norm_num⟩,W p ⟨0,by norm_num⟩)
      ⟨hp',hu _,hWbox p hp' _⟩
  have hG := saddle_smooth_fixed_map_smooth n u (p,W p) hh.1 hh.2.1
    (hden p hp' (W p) (hWbox p hp')).1 (hden p hp' (W p) (hWbox p hp')).2.1
    (hden p hp' (W p) (hWbox p hp')).2.2
  have hWs := smooth_parameter_fixed_point_of_local_lipschitz (saddleSmoothFixedMap n u) W p hG hWc K hK
    (saddleFunctionBox a b) (saddle_function_box_mem_nhds (W p) a b δ hδ hWp) hKlip hfix
  intro t ht
  let v : SmoothUnitInterval:=⟨Real.exp (t+1),⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩⟩
  have hE : ContDiffAt ℝ (⊤:ℕ∞) (fun q=>W q v) p :=
    ((saddleUnitEvalCLM v).contDiff.contDiffAt).comp p hWs
  have he : (fun q=>Y q t)=ᶠ[𝓝 p] (fun q=>W q v) := by
    filter_upwards [mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall] with q hq
    rw [hWeval q hq]
    unfold ancientCompactify
    have hv : 0<(v:ℝ) := Real.exp_pos _
    rw [ite_eq_right (not_le_of_gt hv)]
    change Y q t=Y q (Real.log (Real.exp (t+1))-1)
    rw [Real.log_exp]
    congr 1
    ring
  exact hE.congr_of_eventuallyEq he

end
end ViramelisIV
#print axioms ViramelisIV.joint_ancient_smooth_tail
