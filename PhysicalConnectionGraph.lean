module
public import LocalPhysicalGraph
public import ForwardRepulsionZero
public import ClampedODE

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem shooting_g_lipschitz_on_height (b H c k η l n : ℝ)
    (hb : 0<b ∧ b<1) (hl : 0<l ∧ l<n ∧ n<b) (hη : 0<η) :
    ∃ C≥0,∀ p∈Icc l n,∀ q∈Icc l n,
      |shootingG b H c η p-shootingG b H c η q|≤C*|p-q| := by
  obtain ⟨K,_,hLip,_⟩ := clampRect_extension (shootingVector b H c k η) l n hl.2.1.le
    (shootingVector_contDiffOn b H c k η l n hb hl.1 hl.2.2 hη)
  refine ⟨4*(K:ℝ),by positivity,?_⟩
  intro p hp q hq
  have hh := hLip.dist_le_mul ((1/2:ℝ),p) ((1/2:ℝ),q)
  rw [Function.comp_apply,Function.comp_apply,
    clampRect_eq l n _ ⟨⟨by norm_num,by norm_num⟩,hp⟩,
    clampRect_eq l n _ ⟨⟨by norm_num,by norm_num⟩,hq⟩] at hh
  simp only [shootingVector,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,max_eq_right (abs_nonneg (p-q)),max_le_iff] at hh
  have h := hh.1
  unfold X at h
  norm_num at h
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤(1/4:ℝ))] at h
  nlinarith only [h]

theorem physical_connection_eventually_on_graph (x m G : ℝ→ℝ) (s b l n H c k η d : ℝ)
    (hb : 0<b ∧ b<1) (hl : 0<l ∧ l<n ∧ n<b) (hη : 0<η)
    (hk : k<shootingK0 b) (hf : activeF b H c l=0) (hFn : shootingF b k n=1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ m t∈Icc l n ∧ 1-x t∈Ioo 0 d)
    (hxd : ∀ t≥s,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (shootingW b k x m t) t)
    (hxlim : Tendsto x atTop (𝓝 1)) (_hmlim : Tendsto m atTop (𝓝 n))
    (hGlim : Tendsto G (𝓝[>] 0) (𝓝 n))
    (hG : ∀ u∈Ioo 0 d,l<G u ∧ G u<n ∧ HasDerivAt G
      (-(shootingF b k (G u)-(1-u))/(X (1-u)*shootingG b H c η (G u))) u) :
    ∃ S≥s,∀ t≥S,m t=G (1-x t) := by
  let u:=fun t=>1-x t
  let z:=fun t=>G (u t)
  let D:=fun t=>m t-z t
  let K:=fun t=>(shootingF b k (z t)-x t)/shootingG b H c η (z t)
  let μ:=(shootingK0 b-k)/b
  have hμ : 0<μ := div_pos (sub_pos.mpr hk) hb.1
  obtain ⟨C,hC,hLip⟩ := shooting_g_lipschitz_on_height b H c k η l n hb hl hη
  have huL : Tendsto u atTop (𝓝 0) := by simpa only [u,sub_self] using hxlim.const_sub 1
  have hu' : Tendsto u atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨huL,by
    filter_upwards [eventually_ge_atTop s] with t ht
    exact (hstate t ht).2.2.1⟩
  have hzL : Tendsto z atTop (𝓝 n) := hGlim.comp hu'
  have hn : 0<n ∧ n<b := ⟨lt_trans hl.1 hl.2.1,hl.2.2⟩
  have hg0 : 0<shootingG b H c η n :=
    (shooting_g_sign b H c η n l hb hη hn ⟨hl.1,lt_trans hl.2.1 hl.2.2⟩ hf).2.1.mpr hl.2.1
  have hKL : Tendsto K atTop (𝓝 0) := by
    have hF := (shootingF_derivative b k n hn.2.ne).continuousAt.tendsto.comp hzL
    have hg := (shootingG_height_differentiable b H c η n hb hn hη).continuousAt.tendsto.comp hzL
    have hh := (hF.sub hxlim).div hg hg0.ne'
    rw [hFn,sub_self,zero_div] at hh
    exact hh
  obtain ⟨T,hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hKL (μ/(2*(C+1))) (div_pos hμ (by linarith)))
  let S:=max s T
  have hSt (t : ℝ) (ht : S≤t) : s≤t := le_trans (le_max_left _ _) ht
  have hTt (t : ℝ) (ht : S≤t) : T≤t := le_trans (le_max_right _ _) ht
  have hBounds : ∀ t≥S,0≤(D t)^2 ∧ (D t)^2≤(n-l)^2 := by
    intro t ht
    have hm := (hstate t (hSt t ht)).2.1
    have hz := hG (u t) (hstate t (hSt t ht)).2.2
    exact ⟨sq_nonneg _,by
      unfold D z
      nlinarith [mul_nonneg (show 0≤n-l-(m t-G (u t)) by linarith [hm.1,hm.2,hz.1,hz.2.1])
        (show 0≤n-l+(m t-G (u t)) by linarith [hm.1,hm.2,hz.1,hz.2.1])]⟩
  have hDer : ∀ t≥S,∃ v,HasDerivAt (fun t=>(D t)^2) v t ∧ μ*(D t)^2≤v := by
    intro t ht
    have hh := hstate t (hSt t ht)
    have hzg := hG (u t) hh.2.2
    have hgap := hT t (hTt t ht)
    rw [Real.dist_eq,sub_zero] at hgap
    have hkg : |K t| *C<μ/2 := by
      have hh := (lt_div_iff₀ (show 0<2*(C+1) by linarith)).mp hgap
      nlinarith [abs_nonneg (K t)]
    have hg : 0<shootingG b H c η (z t) :=
      (shooting_g_sign b H c η (z t) l hb hη ⟨lt_trans hl.1 hzg.1,lt_trans hzg.2.1 hl.2.2⟩
        ⟨hl.1,lt_trans hl.2.1 hl.2.2⟩ hf).2.1.mpr hzg.1
    have hx0 : X (x t)≠0 := by unfold X; exact (mul_pos hh.1.1 (sub_pos.mpr hh.1.2)).ne'
    have hGd : HasDerivAt G (-(shootingF b k (z t)-x t)/(X (x t)*shootingG b H c η (z t))) (u t) := by
      convert hzg.2.2 using 1
      unfold u
      rw [sub_sub_cancel]
    let dg:=shootingG b H c η (m t)-shootingG b H c η (z t)
    let df:=shootingF b k (m t)-shootingF b k (z t)
    have hDd : HasDerivAt D (df-K t*dg) t := by
      have h := (hmd t (hSt t ht)).sub (hGd.comp t ((hxd t (hSt t ht)).const_sub 1))
      convert h using 1
      · rfl
      · unfold df K dg shootingW
        field_simp [hx0,hg.ne']
        ring
    have hdf : df=shootingSecant b k (m t) (z t)*D t :=
      shootingF_secant_exact b k (m t) (z t) (lt_of_le_of_lt hh.2.1.2 hl.2.2).ne (lt_trans hzg.2.1 hl.2.2).ne
    have hslope := shooting_secant_lower_bound b k (m t) (z t) hb.1 hk
      ⟨le_trans hl.1.le hh.2.1.1,lt_of_le_of_lt hh.2.1.2 hl.2.2⟩
      ⟨(lt_trans hl.1 hzg.1).le,lt_trans hzg.2.1 hl.2.2⟩
    have hGbd : |dg|≤C*|D t| := hLip (m t) hh.2.1 (z t) ⟨hzg.1.le,hzg.2.1.le⟩
    have hprod : D t*(K t*dg)≤(μ/2)*(D t)^2 := by
      have h1 := mul_le_mul_of_nonneg_left hGbd (mul_nonneg (abs_nonneg (D t)) (abs_nonneg (K t)))
      have h2 := mul_le_mul_of_nonneg_right hkg.le (sq_nonneg (D t))
      have heq : |D t| *|K t| *(C*|D t|)=|K t| *C*(D t)^2 := by rw [←sq_abs (D t)]; ring
      rw [heq] at h1
      calc D t*(K t*dg)≤|D t*(K t*dg)| := le_abs_self _
        _ = |D t| *|K t| *|dg| := by simp only [abs_mul]; ring
        _ ≤ _ := le_trans h1 h2
    have h1 := mul_le_mul_of_nonneg_right hslope (sq_nonneg (D t))
    refine ⟨2*D t*(df-K t*dg),?_,?_⟩
    · convert hDd.pow 2 using 1
      norm_num
    · rw [hdf]
      nlinarith only [h1,hprod]
  have hzero := bounded_forward_repulsion_zero (fun t=>(D t)^2) S μ ((n-l)^2) hμ hBounds hDer
  exact ⟨S,le_max_left _ _,fun t ht=>sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero t ht))⟩

end
end ViramelisIV
#print axioms ViramelisIV.shooting_g_lipschitz_on_height
#print axioms ViramelisIV.physical_connection_eventually_on_graph
