module
public import AncientLinearFamily

@[expose] public section


open Set Filter Asymptotics Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem finite_dimensional_lipschitz_line_to_fderiv (f : ShootingFullParams→ℝ) (p : ShootingFullParams)
    (L : ShootingFullParams→L[ℝ] ℝ) (r K : ℝ) (hr : 0<r) (hK : 0≤K)
    (hLip : ∀ x∈closedBall p r,∀ y∈closedBall p r,|f x-f y|≤K*dist x y)
    (hline : ∀ v,HasDerivAt (fun a:ℝ=>f (p+a • v)) (L v) 0) : HasFDerivAt f L p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro e he
  let S:=sphere (0:ShootingFullParams) 1
  let δ:=e/(2*(K+‖L‖+1))
  have hδ : 0<δ := div_pos he (by positivity)
  have hc : IsCompact S := isCompact_sphere _ _
  obtain ⟨N,hN⟩:=hc.elim_finite_subcover (fun v:S=>ball (v:ShootingFullParams) δ)
    (fun _=>isOpen_ball) (by intro v hv; exact mem_iUnion.mpr ⟨⟨v,hv⟩,mem_ball_self hδ⟩)
  have hsmall (v : S) : ∀ᶠ a:ℝ in 𝓝 0, |f (p+a • (v:ShootingFullParams))-f p-a*L v|≤(e/2)*|a| := by
    have hh := (hline (v:ShootingFullParams)).isLittleO
    have hh' := (isLittleO_iff.mp hh) (show 0<e/2 by linarith)
    simpa [Real.norm_eq_abs,smul_eq_mul] using hh'
  have hall : ∀ᶠ a:ℝ in 𝓝 0, ∀ v∈N,|f (p+a • (v:ShootingFullParams))-f p-a*L v|≤(e/2)*|a| := by
    classical
    exact (Filter.eventually_all_finset N).mpr (fun v _=>hsmall v)
  obtain ⟨s,hs,hss⟩ := Metric.eventually_nhds_iff.mp hall
  have hsr : 0<min s r := lt_min hs hr
  filter_upwards [Metric.ball_mem_nhds (0:ShootingFullParams) hsr] with x hx
  rw [Metric.mem_ball,dist_zero_right] at hx
  by_cases hx0 : x=0
  · simp [hx0]
  have hxpos : 0<‖x‖ := norm_pos_iff.mpr hx0
  let v : ShootingFullParams:=‖x‖⁻¹ • x
  have hv : ‖v‖=1 := by rw [show v=‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hxpos),inv_mul_cancel₀ hxpos.ne']
  have hvS : v∈S := by simp [S,hv]
  obtain ⟨w,hw⟩:=mem_iUnion.mp (hN hvS)
  obtain ⟨hwN,hvw⟩:=mem_iUnion.mp hw
  have hww : ‖(w:ShootingFullParams)‖=1 := by
    have hwprop := w.property
    change dist (w:ShootingFullParams) 0=1 at hwprop
    rwa [dist_zero_right] at hwprop
  have hxv : ‖x‖ • v=x := by dsimp [v]; rw [smul_smul,mul_inv_cancel₀ hxpos.ne',one_smul]
  have hpoint : p+x∈closedBall p r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact (lt_of_lt_of_le hx (min_le_right _ _)).le
  have hpoint' : p+‖x‖ • (w:ShootingFullParams)∈closedBall p r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hxpos,hww,mul_one]
    exact (lt_of_lt_of_le hx (min_le_right _ _)).le
  have hdist : dist (p+x) (p+‖x‖ • (w:ShootingFullParams))=‖x‖*dist v w := by
    rw [dist_eq_norm,show p+x-(p+‖x‖ • (w:ShootingFullParams))=‖x‖ • (v-w) by rw [smul_sub,hxv]; abel,norm_smul,Real.norm_eq_abs,abs_of_pos hxpos,dist_eq_norm]
  have hL : |L x-‖x‖*L w|≤‖L‖*‖x‖*dist v w := by
    rw [← show L (‖x‖ • (w:ShootingFullParams))=‖x‖*L w by simp,← map_sub,show x-‖x‖ • (w:ShootingFullParams)=‖x‖ • (v-w) by rw [smul_sub,hxv],map_smul,smul_eq_mul,abs_mul,abs_of_pos hxpos]
    have h := L.le_opNorm (v-(w:ShootingFullParams))
    rw [Real.norm_eq_abs,← dist_eq_norm] at h
    nlinarith only [mul_le_mul_of_nonneg_left h hxpos.le]
  have hn : |f (p+‖x‖ • (w:ShootingFullParams))-f p-‖x‖*L w|≤(e/2)*|‖x‖| := hss (show ‖x‖∈ball (0:ℝ) s by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hxpos]; exact lt_of_lt_of_le hx (min_le_left _ _)) w hwN
  rw [abs_of_pos hxpos] at hn
  have hlip := hLip _ hpoint _ hpoint'
  rw [hdist] at hlip
  have hvw' : dist v w≤δ := (mem_ball.mp hvw).le
  have hbd : (K+‖L‖)*dist v w≤e/2 := by
    have ha := mul_le_mul_of_nonneg_left hvw' (show 0≤K+‖L‖ by positivity)
    have hb : (K+‖L‖+1)*δ=e/2 := by unfold δ; field_simp
    nlinarith
  rw [Real.norm_eq_abs]
  calc |f (p+x)-f p-L x| ≤ |f (p+x)-f (p+‖x‖ • (w:ShootingFullParams))|+
      |f (p+‖x‖ • (w:ShootingFullParams))-f p-‖x‖*L w|+|L x-‖x‖*L w| := by
        have h1 := abs_add_le (f (p+x)-f (p+‖x‖ • (w:ShootingFullParams))) (f (p+‖x‖ • (w:ShootingFullParams))-f p-‖x‖*L w)
        have h2 := abs_sub (f (p+x)-f p-‖x‖*L w) (L x-‖x‖*L w)
        have h1' : |f (p+x)-f p-‖x‖*L w|≤|f (p+x)-f (p+‖x‖ • (w:ShootingFullParams))|+|f (p+‖x‖ • (w:ShootingFullParams))-f p-‖x‖*L w| := by
          rw [show f (p+x)-f p-‖x‖*L w=(f (p+x)-f (p+‖x‖ • (w:ShootingFullParams)))+(f (p+‖x‖ • (w:ShootingFullParams))-f p-‖x‖*L w) by ring]
          exact h1
        rw [show f (p+x)-f p-L x=(f (p+x)-f p-‖x‖*L w)-(L x-‖x‖*L w) by ring]
        exact h2.trans (by gcongr)
    _ ≤ e*‖x‖ := by nlinarith only [hlip,hn,hL,mul_le_mul_of_nonneg_right hbd hxpos.le]

end
end ViramelisIV
#print axioms ViramelisIV.finite_dimensional_lipschitz_line_to_fderiv
