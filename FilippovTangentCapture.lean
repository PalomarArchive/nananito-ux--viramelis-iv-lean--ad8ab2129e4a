module
public import FilippovWallCapture
public import DynamicsLogitLimit

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem filippov_logit_on_wall (x m : ℝ→ℝ) (s T a c : ℝ)
    (hst : s≤T) (hcx : Continuous x)
    (hstate : ∀ t≥s,0<x t ∧ x t<1)
    (hxd : ∀ t≥s,HasDerivWithinAt x (X (x t)*fullF a c (m t)) (Ioi t) t)
    (hwall : ∀ t∈Icc s T,m t=a) :
    logit (x T)-logit (x s)= -c*(T-s) := by
  let f:=fun t=>logit (x t)
  have hc : ContinuousOn f (Icc s T) := by
    intro t ht
    exact ((logit_deriv (x t) (hstate t ht.1)).continuousAt.comp hcx.continuousAt).continuousWithinAt
  have hd : ∀ t∈Ioo s T,HasDerivWithinAt f (-c) (Ioi t) t := by
    intro t ht
    have hh := (logit_deriv (x t) (hstate t ht.1.le)).comp_hasDerivWithinAt t (hxd t ht.1.le)
    have hX : X (x t)≠0 := (mul_pos (hstate t ht.1.le).1 (sub_pos.mpr (hstate t ht.1.le).2)).ne'
    rw [hwall t ⟨ht.1.le,ht.2.le⟩,fullF_inactive a c a le_rfl] at hh
    change HasDerivWithinAt (logit ∘ x) (-c) (Ioi t) t
    convert hh using 1
    field_simp [hX]
  have h1 := right_deriv_upper_bound f (fun _=>-c) s T (-c) hst hc hd (fun _ _=>le_rfl)
  have h2 := right_deriv_lower_bound f (fun _=>-c) s T (-c) hst hc hd (fun _ _=>le_rfl)
  exact le_antisymm h1 h2

theorem filippov_wall_reaches_tangent (x m B : ℝ→ℝ) (s a b k c η : ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hη : 0<η) (hc : 0<c)
    (hI : 0 < inactiveB k a) (hcx : Continuous x) (hcm : Continuous m)
    (hm : m s=a)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivWithinAt x (X (x t)*fullF a c (m t)) (Ioi t) t)
    (hmd : ∀ t≥s,HasDerivWithinAt m (η*M (m t)*B t) (Ioi t) t)
    (hB : ∀ t≥s,fullFilippovNormal a b k (x t) (m t) (B t))
    (hstart : (1/2-k*a)/(b-a)<x s) :
    ∃ T>s, x T=(1/2-k*a)/(b-a) ∧ (∀ t∈Icc s T,m t=a) ∧
      T-s=(logit (x s)-logit ((1/2-k*a)/(b-a)))/c := by
  let z:=(1/2-k*a)/(b-a)
  have hz0 : 0<z := by unfold z; exact div_pos hI (sub_pos.mpr hab)
  have hz1 : z<1 := lt_trans hstart (hstate s le_rfl).1.2
  have hA (t : ℝ) (ht : z<x t) : activeB b k (x t) a<0 := by
    have h := mul_lt_mul_of_pos_right ht (sub_pos.mpr hab)
    unfold z at h
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')] at h
    unfold activeB
    linarith
  let V:=s+(logit (x s)-logit z)/c+1
  have hg : logit z<logit (x s) := logit_strictMono_unit ⟨hz0,hz1⟩ (hstate s le_rfl).1 hstart
  have hV : s<V := by unfold V; linarith [div_pos (sub_pos.mpr hg) hc]
  have hex : ∃ t∈Icc s V,x t=z := by
    by_contra hn
    have hgt : ∀ t∈Icc s V,z<x t := by
      intro t ht
      by_contra hneg
      push Not at hneg
      obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' ht.1 hcx.continuousOn (show z∈Icc (x t) (x s) from ⟨hneg,hstart.le⟩)
      exact hn ⟨u,⟨hu.1,le_trans hu.2 ht.2⟩,hu'⟩
    have hstick := filippov_sticks_until_tangent x m B s V a b k η ha hη hcx hcm hm hI
      (fun t ht=>hA t (hgt t ⟨ht.1,ht.2.le⟩)) (fun t ht=>(hstate t ht).2) hmd hB
    have hlog := filippov_logit_on_wall x m s V a c hV.le hcx (fun t ht=>(hstate t ht).1) hxd hstick
    have hi := logit_strictMono_unit ⟨hz0,hz1⟩ (hstate V hV.le).1 (hgt V ⟨hV.le,le_rfl⟩)
    have he : c*(V-s)=logit (x s)-logit z+c := by unfold V; field_simp [hc.ne']; ring
    linarith
  let S:= Icc s V ∩ x ⁻¹' ({z}:Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hcx)
  obtain ⟨T,hT⟩ := hcS.exists_isLeast (by obtain ⟨u,hu,he⟩:=hex; exact ⟨u,⟨hu,he⟩⟩)
  have hTx : x T=z := hT.1.2
  have hst : s<T := lt_of_le_of_ne hT.1.1.1 (by intro he; linarith [he ▸ hTx,hstart])
  have hgt : ∀ t∈Ico s T,z<x t := by
    intro t ht
    by_contra hneg
    push Not at hneg
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' ht.1 hcx.continuousOn (show z∈Icc (x t) (x s) from ⟨hneg,hstart.le⟩)
    have huS : u∈S := ⟨⟨hu.1,le_trans hu.2 (le_trans ht.2.le hT.1.1.2)⟩,hu'⟩
    linarith [hT.2 huS,hu.2,ht.2]
  have hstick := filippov_sticks_until_tangent x m B s T a b k η ha hη hcx hcm hm hI
    (fun t ht=>hA t (hgt t ht)) (fun t ht=>(hstate t ht).2) hmd hB
  have hlog := filippov_logit_on_wall x m s T a c hst.le hcx (fun t ht=>(hstate t ht).1) hxd hstick
  refine ⟨T,hst,hTx,hstick,?_⟩
  rw [hTx] at hlog
  exact (eq_div_iff hc.ne').mpr (by linarith)

end
end ViramelisIV
#print axioms ViramelisIV.filippov_logit_on_wall
#print axioms ViramelisIV.filippov_wall_reaches_tangent