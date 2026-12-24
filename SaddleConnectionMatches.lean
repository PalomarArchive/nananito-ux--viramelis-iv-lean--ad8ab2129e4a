module
public import ForwardRepulsionZero
public import ShootingVariationalPartials
public import ShootingRatioRegular

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem saddle_ancient_matches_connection (x m Y : ℝ→ℝ) (a b l n H c k η ε r : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b) (hk : k<shootingK0 b)
    (hη : 0<η) (hf : activeF b H c l=0) (hFn : shootingF b k n=1)
    (hε : 0<ε) (hr : 0<r)
    (hcx : Continuous x) (hcm : Continuous m)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a n)
    (hxd : ∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (shootingW b k x m t) t)
    (hw : ∀ t>0,0<shootingW b k x m t)
    (hxlim : Tendsto x atTop (𝓝 1)) (hmlim : Tendsto m atTop (𝓝 n))
    (hY : ∀ t≤0,Y t∈Icc (1/(shootingSlope b k n+shootingG b H c η n)-r)
      (1/(shootingSlope b k n+shootingG b H c η n)+r))
    (hYd : ∀ t<0,HasDerivAt Y (saddleRegularField b n H c k η (ε*Real.exp t) (Y t)) t)
    (β : ℝ) (hβ : 0<β)
    (hcontract : ∀ u∈Icc 0 ε,
      ∀ p∈Icc (1/(shootingSlope b k n+shootingG b H c η n)-r) (1/(shootingSlope b k n+shootingG b H c η n)+r),
      ∀ q∈Icc (1/(shootingSlope b k n+shootingG b H c η n)-r) (1/(shootingSlope b k n+shootingG b H c η n)+r),
      (p-q)*(saddleRegularField b n H c k η u p-saddleRegularField b n H c k η u q)≤ -β*(p-q)^2) :
    ∃ S≥0,∀ t≥S,(n-m t)/(1-x t)=Y (Real.log ((1-x t)/ε)) := by
  let y0:=1/(shootingSlope b k n+shootingG b H c η n)
  let y:=fun t=>(n-m t)/(1-x t)
  let σ:=fun t=>Real.log ((1-x t)/ε)
  let z:=Y∘σ
  let G:=saddleRegularField b n H c k η
  let a0:=y0-r
  let b0:=y0+r
  have hn : 0<n ∧ n<b := ⟨by linarith [ha.1,ha.2,hl.1],hl.2⟩
  have hg : 0<shootingG b H c η n :=
    (shooting_g_sign b H c η n l hb hη hn ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩ hf).2.1.mpr hl.1
  let γ:=shootingG b H c η n/2
  have hγ : 0<γ := div_pos hg (by norm_num)
  have hyL : Tendsto y atTop (𝓝 y0) := shooting_saddle_ratio_limit x m a b l n H c k η hb ha hl hk hη hf hFn hcx hcm hstate hxd hmd hw hxlim hmlim
  have huL : Tendsto (fun t=>1-x t) atTop (𝓝 0) := by simpa only [sub_self] using hxlim.const_sub 1
  have hgL : Tendsto (fun t=>shootingG b H c η (m t)) atTop (𝓝 (shootingG b H c η n)) :=
    (shootingG_height_differentiable b H c η n hb hn hη).continuousAt.tendsto.comp hmlim
  have hprodL : Tendsto (fun t=>x t*shootingG b H c η (m t)) atTop (𝓝 (shootingG b H c η n)) := by
    simpa only [one_mul] using hxlim.mul hgL
  have he1 : ∀ᶠ t in atTop,y t∈Ioo a0 b0 := hyL (Ioo_mem_nhds (show a0<y0 by unfold a0; linarith) (show y0<b0 by unfold b0; linarith))
  have he2 : ∀ᶠ t in atTop,1-x t<ε := huL (Iio_mem_nhds hε)
  have he3 : ∀ᶠ t in atTop,γ<x t*shootingG b H c η (m t) := hprodL (Ioi_mem_nhds (show γ<shootingG b H c η n by unfold γ; linarith))
  obtain ⟨S,hS⟩ := eventually_atTop.mp ((he1.and he2).and he3)
  let s:=max S 0
  have hs : 0≤s := le_max_right _ _
  have hev (t : ℝ) (ht : s≤t) := hS t (le_trans (le_max_left S 0) ht)
  have hσ (t : ℝ) (ht : s≤t) : σ t<0 :=
    Real.log_neg (div_pos (sub_pos.mpr (hstate t (le_trans hs ht)).1.2) hε)
      ((div_lt_iff₀ hε).mpr (by linarith [(hev t ht).1.2]))
  have hGpos (t : ℝ) (ht : s≤t) : 0<shootingG b H c η (m t) := by
    have hh := (hev t ht).2
    exact pos_of_mul_pos_right (lt_trans hγ hh) (hstate t (le_trans hs ht)).1.1.le
  have hσd (t : ℝ) (ht : s≤t) : HasDerivAt σ (-(x t*shootingG b H c η (m t))) t :=
    shooting_log_height_derivative x t ε (shootingG b H c η (m t)) hε (hstate t (le_trans hs ht)).1 (hxd t (le_trans hs ht))
  have hzy (t : ℝ) (ht : s≤t) : z t∈Icc a0 b0 := hY (σ t) (hσ t ht).le
  have hyd (t : ℝ) (ht : s≤t) :
    HasDerivAt y (-(x t*shootingG b H c η (m t))*G (1-x t) (y t)) t :=
    shooting_ratio_regular_derivative x m t b k n H c η hn.2.ne (lt_of_le_of_lt (hstate t (le_trans hs ht)).2.2 hn.2).ne
      (hstate t (le_trans hs ht)).1 hFn (hGpos t ht) (hxd t (le_trans hs ht)) (hmd t (le_trans hs ht))
  have hzd (t : ℝ) (ht : s≤t) :
    HasDerivAt z (-(x t*shootingG b H c η (m t))*G (1-x t) (z t)) t := by
    have hh := (hYd (σ t) (hσ t ht)).comp t (hσd t ht)
    have hεexp : ε*Real.exp (σ t)=1-x t := by unfold σ; rw [Real.exp_log (div_pos (sub_pos.mpr (hstate t (le_trans hs ht)).1.2) hε),mul_div_cancel₀ _ hε.ne']
    convert hh using 1
    rw [hεexp]; unfold G z; simp only [Function.comp_apply]; ring
  let d:=fun t=>(y t-z t)^2
  have hstate' : ∀ t≥s,0≤d t ∧ d t≤(2*r)^2 := by
    intro t ht
    have hy := (hev t ht).1.1
    have hz := hzy t ht
    unfold d
    refine ⟨sq_nonneg _,?_⟩
    unfold a0 b0 at hy hz
    nlinarith [mul_nonneg (show 0≤2*r-(y t-z t) by linarith [hy.1,hy.2,hz.1,hz.2])
      (show 0≤2*r+(y t-z t) by linarith [hy.1,hy.2,hz.1,hz.2])]
  have hdd : ∀ t≥s,∃ v,HasDerivAt d v t ∧ (2*γ*β)*d t≤v := by
    intro t ht
    let W:=x t*shootingG b H c η (m t)
    have hW : γ<W := (hev t ht).2
    have hW0 : 0<W := lt_trans hγ hW
    have h := hcontract (1-x t) ⟨sub_nonneg.mpr (hstate t (le_trans hs ht)).1.2.le,(hev t ht).1.2.le⟩
      (y t) (Ioo_subset_Icc_self (hev t ht).1.1) (z t) (hzy t ht)
    let v:=2*(y t-z t)*(-W*(G (1-x t) (y t)-G (1-x t) (z t)))
    refine ⟨v,?_,?_⟩
    · convert ((hyd t ht).sub (hzd t ht)).pow 2 using 1
      simp only [Pi.sub_apply]
      unfold v W
      ring
    · have h1:=mul_le_mul_of_nonneg_left h hW0.le
      have h2:=mul_le_mul_of_nonneg_right hW.le (mul_nonneg hβ.le (sq_nonneg (y t-z t)))
      unfold v d
      nlinarith only [h1,h2]
  have hzero := bounded_forward_repulsion_zero d s (2*γ*β) ((2*r)^2) (by positivity) hstate' hdd
  refine ⟨s,hs,?_⟩
  intro t ht
  have hh := hzero t ht
  unfold d at hh
  have he := sq_eq_zero_iff.mp hh
  exact sub_eq_zero.mp he

end
end ViramelisIV
#print axioms ViramelisIV.saddle_ancient_matches_connection
