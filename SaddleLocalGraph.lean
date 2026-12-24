module
public import SaddleAncientGraph

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem saddle_local_graph_exists (b n l H c k η : ℝ)
    (hb : 0<b ∧ b<1) (hl : 0<l ∧ l<n ∧ n<b) (hk : k<shootingK0 b)
    (hη : 0<η) (hf : activeF b H c l=0) (hFn : shootingF b k n=1) :
    ∃ ε>0,ε<1 ∧ ∃ m : ℝ→ℝ,
      (∀ u∈Ioo 0 ε,l<m u ∧ m u<n) ∧
      (∀ u∈Ioo 0 ε,HasDerivAt m
        (-(shootingF b k (m u)-(1-u))/(X (1-u)*shootingG b H c η (m u))) u) ∧
      Tendsto m (𝓝[>] 0) (𝓝 n) := by
  obtain ⟨ε,r,hε,hε1,hr,hr0,y,hy,hyd,hgeo⟩ := saddle_ancient_graph_exists b n l H c k η hb hl hk hη hf
  let m:=fun u=>n-u*y (Real.log (u/ε))
  have hlog (u : ℝ) (hu : u∈Ioo 0 ε) : Real.log (u/ε)<0 :=
    Real.log_neg (div_pos hu.1 hε) ((div_lt_iff₀ hε).mpr (by linarith [hu.2]))
  have hE (u : ℝ) (hu : u∈Ioo 0 ε) : ε*Real.exp (Real.log (u/ε))=u := by
    rw [Real.exp_log (div_pos hu.1 hε),mul_div_cancel₀ _ hε.ne']
  have hm : ∀ u∈Ioo 0 ε,l<m u ∧ m u<n := by
    intro u hu
    have hh := hgeo (Real.log (u/ε)) (hlog u hu).le
    rw [hE u hu] at hh
    have hyy := (hy (Real.log (u/ε)) (hlog u hu).le).1
    exact ⟨hh.1,by unfold m; exact sub_lt_self _ (mul_pos hu.1 (by linarith))⟩
  refine ⟨ε,hε,hε1,m,hm,?_,?_⟩
  · intro u hu
    let t:=Real.log (u/ε)
    have ht : t<0 := hlog u hu
    have hY := hyd t ht
    have htD : HasDerivAt (fun z=>Real.log (z/ε)) (1/u) u := by
      have hh := (Real.hasDerivAt_log (div_pos hu.1 hε).ne').comp u ((hasDerivAt_id u).div_const ε)
      convert hh using 1
      · rfl
      · field_simp [hu.1.ne',hε.ne']
    have hh := (hY.comp u htD)
    have hh' := ((hasDerivAt_id u).mul hh).const_sub n
    convert hh' using 1
    · rfl
    · have htE : ε*Real.exp t=u := hE u hu
      change -(shootingF b k (m u)-(1-u))/(X (1-u)*shootingG b H c η (m u)) =
        -(1*y t+u*(saddleRegularField b n H c k η (ε*Real.exp t) (y t)*(1/u)))
      rw [htE,one_mul]
      have hden : 0<shootingG b H c η (m u) := (shooting_g_sign b H c η (m u) l hb hη
        ⟨lt_trans hl.1 (hm u hu).1,lt_trans (hm u hu).2 hl.2.2⟩ ⟨hl.1,lt_trans hl.2.1 hl.2.2⟩ hf).2.1.mpr (hm u hu).1
      have h1 : 0<1-u := by linarith [hu.2,hε1]
      have hsec := shootingF_secant_exact b k n (m u) hl.2.2.ne (lt_trans (hm u hu).2 hl.2.2).ne
      rw [hFn] at hsec
      have hmu : m u=n-u*y t := rfl
      unfold saddleRegularField saddleNumerator saddleDenominator X
      rw [←hmu]
      field_simp [hu.1.ne',hden.ne',h1.ne']
      nlinarith only [hsec,hmu,show (1-shootingF b k (m u))*(1-u)*u =
        shootingSecant b k n (m u)*(n-m u)*(1-u)*u by rw [←hsec]]
  · have hlim0 : Tendsto (fun u:ℝ=>u) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    let y0:=1/(shootingSlope b k n+shootingG b H c η n)
    have hnear : ∀ᶠ u in 𝓝[>] (0:ℝ),u∈Ioo 0 ε := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hε)] with u h1 h2
      exact ⟨h1,h2⟩
    have hprod : Tendsto (fun u=>u*y (Real.log (u/ε))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      apply squeeze_zero' _ _ (by simpa only [zero_mul] using hlim0.mul_const (y0+r))
      · filter_upwards [hnear] with u hu
        exact mul_nonneg hu.1.le (by linarith [(hy _ (hlog u hu).le).1])
      · filter_upwards [hnear] with u hu
        exact mul_le_mul_of_nonneg_left (hy _ (hlog u hu).le).2 hu.1.le
    simpa only [sub_zero] using hprod.const_sub n

end
end ViramelisIV
#print axioms ViramelisIV.saddle_local_graph_exists
