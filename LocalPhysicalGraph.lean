module
public import SaddlePhysicalRhs
public import ShootingRatioRegular

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem local_physical_graph_of_ancient (Y : ℝ→ℝ) (b n H c k η ε d L U : ℝ)
    (hε : 0<ε) (hd : 0<d ∧ d≤ε ∧ d<1)
    (hn : n<b) (hFn : shootingF b k n=1)
    (hL : 0<L) (_hU : L≤U)
    (hY : ∀ t<0,Y t∈Icc L U ∧ HasDerivAt Y (saddleRegularField b n H c k η (ε*Real.exp t) (Y t)) t)
    (hgeom : ∀ u∈Ioo 0 d,0<shootingG b H c η (n-u*Y (Real.log (u/ε))) ∧ n-u*Y (Real.log (u/ε))<b) :
    let Mgraph:=fun u=>n-u*Y (Real.log (u/ε))
    (∀ u∈Ioo 0 d,Mgraph u<n ∧ HasDerivAt Mgraph
      (-(shootingF b k (Mgraph u)-(1-u))/(X (1-u)*shootingG b H c η (Mgraph u))) u) ∧
    Tendsto Mgraph (𝓝[>] 0) (𝓝 n) := by
  dsimp only
  let Mgraph:=fun u=>n-u*Y (Real.log (u/ε))
  have hlog (u : ℝ) (hu : u∈Ioo 0 d) : Real.log (u/ε)<0 :=
    Real.log_neg (div_pos hu.1 hε) ((div_lt_iff₀ hε).mpr (by linarith [hu.2,hd.2.1]))
  constructor
  · intro u hu
    have ht:=hlog u hu
    have hY' := hY _ ht
    have hlt : Mgraph u<n := by unfold Mgraph; exact sub_lt_self _ (mul_pos hu.1 (lt_of_lt_of_le hL hY'.1.1))
    refine ⟨hlt,?_⟩
    have hlogd : HasDerivAt (fun z=>Real.log (z/ε)) (1/u) u := by
      have hh := (Real.hasDerivAt_log (div_pos hu.1 hε).ne').comp u ((hasDerivAt_id u).div_const ε)
      convert hh using 1
      · rfl
      · field_simp [hu.1.ne',hε.ne']
    have hexp : ε*Real.exp (Real.log (u/ε))=u := by rw [Real.exp_log (div_pos hu.1 hε),mul_div_cancel₀ _ hε.ne']
    have hh := ((hasDerivAt_id u).mul (hY'.2.comp u hlogd)).const_sub n
    have hphys := saddle_regular_physical_rhs b n H c k η u (Y (Real.log (u/ε)))
      ⟨hu.1,lt_trans hu.2 hd.2.2⟩ hn (hgeom u hu).2 hFn (hgeom u hu).1.ne'
    rw [hexp] at hh
    convert hh using 1
    · rfl
    · simp only [Function.comp_apply,id_eq,one_mul]
      rw [hphys]
      field_simp [hu.1.ne']
      ring
  · have hlim0 : Tendsto (fun u:ℝ=>u) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hnear : ∀ᶠ u in 𝓝[>] (0:ℝ),u∈Ioo 0 d := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hd.1)] with u h1 h2
      exact ⟨h1,h2⟩
    have hprod : Tendsto (fun u=>u*Y (Real.log (u/ε))) (𝓝[>] 0) (𝓝 0) := by
      apply squeeze_zero' _ _ (by simpa only [zero_mul] using hlim0.mul_const U)
      · filter_upwards [hnear] with u hu
        exact mul_nonneg hu.1.le (le_trans hL.le (hY _ (hlog u hu)).1.1)
      · filter_upwards [hnear] with u hu
        exact mul_le_mul_of_nonneg_left (hY _ (hlog u hu)).1.2 hu.1.le
    simpa only [sub_zero] using hprod.const_sub n

end
end ViramelisIV
#print axioms ViramelisIV.local_physical_graph_of_ancient
