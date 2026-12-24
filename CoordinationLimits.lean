module
public import CoordinationSymmetric

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem bounded_derivative_positive_impossible (f v : ℝ→ℝ) (s B δ : ℝ)
    (hδ : 0<δ) (hb : ∀ t≥s,f t≤B)
    (hf : ∀ t≥s,HasDerivAt f (v t) t) (hv : ∀ t≥s,δ≤v t) : False := by
  let t:=s+(B-f s+1)/δ
  have ht : s<t := by unfold t; have h:=hb s le_rfl; have hp := div_pos (show 0<B-f s+1 by linarith) hδ; linarith
  have hder : ∀ z≥s,HasDerivAt (fun z=>δ*z-f z) (δ-v z) z := by
    intro z hz
    convert ((hasDerivAt_id z).const_mul δ).sub (hf z hz) using 1
    · rfl
    · ring
  have he := derivative_nonpositive_endpoint _ _ s t ht
    (fun z hz=>(hder z hz.1).continuousAt.continuousWithinAt)
    (fun z hz=>hder z hz.1.le)
    (fun z hz=>sub_nonpos.mpr (hv z hz.1.le))
  have ht' : δ*(t-s)=B-f s+1 := by
    unfold t
    field_simp [hδ.ne']
    ring
  nlinarith [hb t ht.le]

theorem symmetric_coordination_above (x y : ℝ→ℝ) (s γ : ℝ)
    (hg : 0<γ) (hs : 1<x s+y s)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s, HasDerivAt x (coordXVel γ (γ/2) (x t) (y t)) t)
    (hyd : ∀ t≥s, HasDerivAt y (coordXVel γ (γ/2) (y t) (x t)) t) :
    Tendsto x atTop (𝓝 1) ∧ Tendsto y atTop (𝓝 1) := by
  let S:=fun t=>x t+y t
  let K:=fun t=>x t+y t-2*x t*y t
  let v:=fun t=>γ*(S t-1)*K t/2
  have hS : ∀ t≥s,HasDerivAt S (v t) t := by
    intro t ht
    convert (symmetric_sum_derivative x y t γ (hxd t ht) (hyd t ht)).add_const 1 using 1
    funext z; dsimp [S]; ring
  have hsign : ∀ t≥s,1<S t := fun t ht=>(symmetric_sum_sign_preserved x y s γ hg hstate hxd hyd t ht).1 hs
  have hK : ∀ t≥s,0<K t := by
    intro t ht
    have hh := hstate t ht
    have h1 := mul_pos hh.1.1 (sub_pos.mpr hh.2.2)
    have h2 := mul_pos hh.2.1 (sub_pos.mpr hh.1.2)
    dsimp [K]
    linarith
  have hmono : MonotoneOn S (Ici s) := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with he|hl
    · simp [he]
    apply (derivative_positive_endpoint S v a b hl
      (fun z hz=>(hS z (le_trans ha hz.1)).continuousAt.continuousWithinAt)
      (fun z hz=>hS z (le_trans ha hz.1.le)) ?_).le
    intro t ht
    unfold v
    exact div_pos (mul_pos (mul_pos hg (sub_pos.mpr (hsign t (le_trans ha ht.1.le)))) (hK t (le_trans ha ht.1.le))) (by norm_num)
  have hbound : ∀ t≥s,S s≤S t ∧ S t≤2 := by
    intro t ht
    refine ⟨hmono (show s∈Ici s by simp) ht ht,?_⟩
    dsimp [S]
    linarith [(hstate t ht).1.2,(hstate t ht).2.2]
  obtain ⟨r,hrl,hru,hr⟩ := monotone_tail_limit S s (S s) 2 hmono hbound
  have hle : ∀ t≥s,S t≤r := by
    intro t ht
    exact ge_of_tendsto hr (by filter_upwards [eventually_ge_atTop t] with z hz; exact hmono ht (le_trans ht hz) hz)
  have he : r=2 := by
    by_contra hn
    have hrl' : 1<r := lt_of_lt_of_le hs hrl
    have hru' : r<2 := lt_of_le_of_ne hru hn
    let δ:=γ*(S s-1)*(2-r)/4
    have hδ : 0<δ := div_pos (mul_pos (mul_pos hg (sub_pos.mpr hs)) (sub_pos.mpr hru')) (by norm_num)
    apply bounded_derivative_positive_impossible S v s 2 δ hδ (fun t ht=>(hbound t ht).2) hS
    intro t ht
    have hh := hstate t ht
    have hk' := (coordination_gap_bounds (x t) (y t) ⟨hh.1.1.le,hh.1.2.le⟩ ⟨hh.2.1.le,hh.2.2.le⟩).2.2
    change S t*(2-S t)/2≤K t at hk'
    have hK' : (2-r)/2≤K t := by
      have hh1 := mul_nonneg (sub_nonneg.mpr (hsign t ht).le) (sub_nonneg.mpr (hbound t ht).2)
      linarith [hle t ht]
    have h1 : γ*(S s-1)≤γ*(S t-1) := mul_le_mul_of_nonneg_left (by linarith [(hbound t ht).1]) hg.le
    have h2 := mul_le_mul h1 hK' (by linarith) (mul_nonneg hg.le (sub_nonneg.mpr (hsign t ht).le))
    unfold δ v
    linarith
  rw [he] at hr
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      have hh := (tendsto_order.mp hr).1 (a+1) (by linarith)
      filter_upwards [hh,eventually_ge_atTop s] with t ht hts
      dsimp [S] at ht
      linarith [(hstate t hts).2.2]
    · intro a ha
      filter_upwards [eventually_ge_atTop s] with t ht
      exact lt_trans (hstate t ht).1.2 ha
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      have hh := (tendsto_order.mp hr).1 (a+1) (by linarith)
      filter_upwards [hh,eventually_ge_atTop s] with t ht hts
      dsimp [S] at ht
      linarith [(hstate t hts).1.2]
    · intro a ha
      filter_upwards [eventually_ge_atTop s] with t ht
      exact lt_trans (hstate t ht).2.2 ha

theorem symmetric_coordination_below (x y : ℝ→ℝ) (s γ : ℝ)
    (hg : 0<γ) (hs : x s+y s<1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s, HasDerivAt x (coordXVel γ (γ/2) (x t) (y t)) t)
    (hyd : ∀ t≥s, HasDerivAt y (coordXVel γ (γ/2) (y t) (x t)) t) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  let u:=fun t=>1-x t
  let w:=fun t=>1-y t
  have hstate' : ∀ t≥s,(0<u t ∧ u t<1) ∧ (0<w t ∧ w t<1) := by
    intro t ht
    have hh:=hstate t ht
    dsimp [u,w]
    exact ⟨⟨by linarith [hh.1.2],by linarith [hh.1.1]⟩,⟨by linarith [hh.2.2],by linarith [hh.2.1]⟩⟩
  have hu : ∀ t≥s,HasDerivAt u (coordXVel γ (γ/2) (u t) (w t)) t := by
    intro t ht
    convert (hxd t ht).const_sub 1 using 1
    unfold u w coordXVel X
    ring
  have hw : ∀ t≥s,HasDerivAt w (coordXVel γ (γ/2) (w t) (u t)) t := by
    intro t ht
    convert (hyd t ht).const_sub 1 using 1
    unfold u w coordXVel X
    ring
  have h := symmetric_coordination_above u w s γ hg (by dsimp [u,w]; linarith) hstate' hu hw
  constructor
  · have hh := (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1:ℝ)) atTop (𝓝 1)).sub h.1
    convert hh using 1
    · funext t; dsimp [u]; ring
    · norm_num
  · have hh := (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1:ℝ)) atTop (𝓝 1)).sub h.2
    convert hh using 1
    · funext t; dsimp [w]; ring
    · norm_num

end
end ViramelisIV
#print axioms ViramelisIV.bounded_derivative_positive_impossible
#print axioms ViramelisIV.symmetric_coordination_above
#print axioms ViramelisIV.symmetric_coordination_below
