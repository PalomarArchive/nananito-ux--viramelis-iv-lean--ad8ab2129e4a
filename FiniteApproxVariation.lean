module
public import AncientFamilyDifferentiable
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem finite_time_approx_linear_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Q D : ℝ→ℝ→E) (A : ℝ→E→L[ℝ] E) (B : ℝ→E)
    (T : ℝ) (K : ℝ≥0) (v0 : E) (hT : 0<T)
    (hK : ∀ t,‖A t‖≤(K:ℝ))
    (hder : ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ),∀ t∈Icc 0 T,HasDerivAt (Q h) (D h t) t)
    (h0 : Tendsto (fun h=>Q h 0) (𝓝[≠] (0:ℝ)) (𝓝 v0))
    (hrem : ∀ e>0,∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ),∀ t∈Icc 0 T,
      dist (D h t) (A t (Q h t)+B t)≤e) :
    ∃ V : ℝ→E, V 0=v0 ∧ TendstoUniformlyOn Q V (𝓝[≠] (0:ℝ)) (Icc 0 T) ∧
      (∀ t∈Icc 0 T,Tendsto (fun h=>Q h t) (𝓝[≠] (0:ℝ)) (𝓝 (V t))) ∧
      ∀ t∈Ioo 0 T,HasDerivAt V (A t (V t)+B t) t := by
  let l:=𝓝[≠] (0:ℝ)
  let F:=fun t v=>A t v+B t
  have hLip : ∀ t,LipschitzWith K (F t) := by
    intro t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    unfold F
    rw [add_sub_add_right_eq_sub,←map_sub]
    exact le_trans ((A t).le_opNorm (x-y)) (mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _))
  have hUniform : ∀ e>0, ∃ U∈l,∀ h∈U,∀ g∈U,∀ t∈Icc 0 T,dist (Q h t) (Q g t)<e := by
    intro e he
    let C:=gronwallBound 1 (K:ℝ) 1 T
    have hC : 0≤C := by
      have hh := gronwallBound_mono (δ:=1) (ε:=1) (K:=K) zero_le_one zero_le_one K.coe_nonneg hT.le
      rw [gronwallBound_x0] at hh
      linarith
    let a:=e/(4*(C+1))
    have ha : 0<a := div_pos he (by linarith)
    have hinit := Metric.tendsto_nhds.mp h0 a ha
    let U:={h:ℝ | (∀ t∈Icc 0 T,HasDerivAt (Q h) (D h t) t) ∧
      dist (Q h 0) v0<a ∧ ∀ t∈Icc 0 T,dist (D h t) (F t (Q h t))≤a}
    have hU : U∈l := (hder.and (hinit.and (hrem a ha)))
    refine ⟨U,hU,?_⟩
    intro h hh g hg t ht
    have hh' : (∀ t∈Icc 0 T,HasDerivAt (Q h) (D h t) t) ∧
      dist (Q h 0) v0<a ∧ ∀ t∈Icc 0 T,dist (D h t) (F t (Q h t))≤a := hh
    have hg' : (∀ t∈Icc 0 T,HasDerivAt (Q g) (D g t) t) ∧
      dist (Q g 0) v0<a ∧ ∀ t∈Icc 0 T,dist (D g t) (F t (Q g t))≤a := hg
    have h0' : dist (Q h 0) (Q g 0)≤2*a := by
      linarith [dist_triangle_right (Q h 0) (Q g 0) v0,hh'.2.1,hg'.2.1]
    have hbd := dist_le_of_approx_trajectories_ODE (v:=F) (K:=K) (f:=Q h) (g:=Q g)
      (f':=D h) (g':=D g) (a:=0) (b:=T) (εf:=a) (εg:=a) (δ:=2*a) hLip
      (fun t ht=>(hh'.1 t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(hh'.1 t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)
      (fun t ht=>hh'.2.2 t ⟨ht.1,ht.2.le⟩)
      (fun t ht=>(hg'.1 t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(hg'.1 t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)
      (fun t ht=>hg'.2.2 t ⟨ht.1,ht.2.le⟩) h0' t ht
    rw [sub_zero] at hbd
    have hmono := gronwallBound_mono (δ:=2*a) (ε:=a+a) (K:=K)
      (by positivity) (by linarith) K.coe_nonneg ht.2
    have heq : gronwallBound (2*a) (K:ℝ) (a+a) T=2*a*C := by
      unfold C gronwallBound
      split_ifs with h
      · ring
      · field_simp [h]; ring
    rw [heq] at hmono
    have haeq : 2*a*(C+1)=e/2 := by unfold a; field_simp [show C+1≠0 by linarith]; ring
    linarith [le_trans hbd hmono]
  have hpoint : ∀ t∈Icc 0 T,∃ v,Tendsto (fun h=>Q h t) l (𝓝 v) := by
    intro t ht
    have hC : Cauchy (Filter.map (fun h=>Q h t) l) := by
      apply Metric.cauchy_iff.mpr
      refine ⟨inferInstance,?_⟩
      intro e he
      obtain ⟨U,hU,hclose⟩ := hUniform e he
      refine ⟨(fun h=>Q h t) '' U,Filter.mem_map.mpr (Filter.mem_of_superset hU (fun h hh=>⟨h,hh,rfl⟩)),?_⟩
      rintro x ⟨h,hh,rfl⟩ y ⟨g,hg,rfl⟩
      exact hclose h hh g hg t ht
    exact CompleteSpace.complete hC
  choose v hv using hpoint
  let V:=fun t=>if ht:t∈Icc 0 T then v t ht else v0
  have hV : ∀ t∈Icc 0 T,Tendsto (fun h=>Q h t) l (𝓝 (V t)) := fun t ht=>by simpa only [V,dite_eq_left ht] using hv t ht
  have hV0 : V 0=v0 := tendsto_nhds_unique (hV 0 ⟨le_rfl,hT.le⟩) h0
  have hU : TendstoUniformlyOn Q V l (Icc 0 T) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro e he
    obtain ⟨U,hU,hclose⟩ := hUniform (e/2) (by positivity)
    filter_upwards [hU] with h hh
    intro t ht
    have h1 : dist (V t) (Q h t)≤e/2 := by
      apply le_of_tendsto ((hV t ht).dist tendsto_const_nhds)
      filter_upwards [hU] with g hg
      exact (hclose g hg h hh t ht).le
    linarith
  have hDU : TendstoUniformlyOn D (fun t=>F t (V t)) l (Ioo 0 T) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro e he
    let δ:=e/(4*((K:ℝ)+1))
    have hδ : 0<δ := div_pos he (by linarith [K.coe_nonneg])
    have hh := Metric.tendstoUniformlyOn_iff.mp hU δ hδ
    filter_upwards [hh,hrem (e/2) (by positivity)] with h hh'h hr
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have he1 := (hLip t).dist_le_mul (V t) (Q h t)
    have he2 := hh'h t ht'
    have h3 : (K:ℝ)*δ<e/2 := by
      have heq : δ*(4*((K:ℝ)+1))=e := by unfold δ; field_simp [show (K:ℝ)+1≠0 by linarith [K.coe_nonneg]]
      nlinarith [K.coe_nonneg]
    have he4 : dist (F t (V t)) (D h t)≤dist (F t (V t)) (F t (Q h t))+dist (F t (Q h t)) (D h t) := dist_triangle _ _ _
    have he5 := hr t ht'
    rw [dist_comm] at he5
    nlinarith [mul_le_mul_of_nonneg_left he2.le K.coe_nonneg]
  refine ⟨V,hV0,hU,hV,?_⟩
  intro t ht
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hDU
    (by filter_upwards [hder] with h hh u hu; exact hh u (Ioo_subset_Icc_self hu))
    (fun u hu=>hV u (Ioo_subset_Icc_self hu)) ht

end
end ViramelisIV
#print axioms ViramelisIV.finite_time_approx_linear_variation
