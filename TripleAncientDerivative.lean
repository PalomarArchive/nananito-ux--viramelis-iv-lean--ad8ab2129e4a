module
public import TripleAncientFamily

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 1500000

theorem triple_ancient_derivative (F : ℝ×ℝ×ℝ→ℝ) (Y : ℝ→ℝ→ℝ) (ρ ε a b β L : ℝ)
    (hρ : 0<ρ) (hε : 0<ε) (hβ : 0<β) (hL : 0≤L)
    (hCD : ∀ z∈regularParameterBox ρ ε a b,ContDiffAt ℝ 1 F z)
    (hD : ∀ z∈regularParameterBox ρ ε a b,partialY F z.1 z.2.1 z.2.2≤ -β)
    (hY : ∀ p∈Icc (-ρ) ρ,(∀ t≤0,Y p t∈Icc a b) ∧
        ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p∈Icc (-ρ) ρ,∀ q∈Icc (-ρ) ρ,∀ t<0,|Y p t-Y q t|≤L*|p-q|) :
    ∃ V : ℝ→ℝ,∃ B≥0,(∀ t<0,|V t|≤B) ∧
      (∀ t<0,HasDerivAt (fun p=>Y p t) (V t) 0) ∧
      ∀ t<0,HasDerivAt V
        (partialY F 0 (ε*Real.exp t) (Y 0 t)*V t+partialP F 0 (ε*Real.exp t) (Y 0 t)) t := by
  let P:=Icc (-ρ) ρ
  have hP0 : (0:ℝ)∈P := ⟨by linarith,hρ.le⟩
  let Ftime:=fun p t y=>F (p,ε*Real.exp t,y)
  let A:=fun t=>partialY F 0 (ε*Real.exp t) (Y 0 t)
  let D:=fun t=>partialP F 0 (ε*Real.exp t) (Y 0 t)
  have hu (t : ℝ) (ht : t≤0) : ε*Real.exp t∈Icc 0 ε := by
    have hh := Real.exp_le_exp.mpr ht
    rw [Real.exp_zero] at hh
    exact ⟨mul_nonneg hε.le (Real.exp_pos _).le,by nlinarith [mul_le_mul_of_nonneg_left hh hε.le]⟩
  obtain ⟨B,hB,hBD⟩ := triple_partial_uniform_bounds F ρ ε a b hCD
  have hA (t : ℝ) (ht : t≤0) : A t≤ -β := hD (0,ε*Real.exp t,Y 0 t) ⟨hP0,hu t ht,(hY 0 hP0).1 t ht⟩
  have hAB : ∀ t≤0,|A t|≤B ∧ |D t|≤B := by
    intro t ht
    exact (hBD (0,ε*Real.exp t,Y 0 t) ⟨hP0,hu t ht,(hY 0 hP0).1 t ht⟩).symm
  have hLocal : ∀ T<0,∃ v : ℝ→ℝ,(∀ t≤T,|v t|≤B/β+1) ∧
      (∀ t<T,HasDerivAt (fun p=>Y p t) (v t) 0) ∧ ∀ t<T,HasDerivAt v (A t*v t+D t) t := by
    intro T hT
    let AT:=fun t=>A (min t T)
    let DT:=fun t=>D (min t T)
    have htc : Continuous (fun t:ℝ=>min t T) := continuous_id.min continuous_const
    have hYA : ContinuousOn (Y 0) (Iic T) := fun t ht=>((hY 0 hP0).2 t (lt_of_le_of_lt ht hT)).continuousAt.continuousWithinAt
    have hZc : ContinuousOn (fun t : ℝ=>((0:ℝ),ε*Real.exp t,Y 0 t)) (Iic T) :=
      continuousOn_const.prodMk ((by fun_prop : Continuous (fun t:ℝ=>ε*Real.exp t)).continuousOn.prodMk hYA)
    have hZmap : MapsTo (fun t:ℝ=>(0,ε*Real.exp t,Y 0 t)) (Iic T) (regularParameterBox ρ ε a b) :=
      fun t ht=>⟨hP0,hu t (le_trans ht hT.le),(hY 0 hP0).1 t (le_trans ht hT.le)⟩
    let zfun : ℝ → ℝ×ℝ×ℝ := fun t => (0,ε*Real.exp t,Y 0 t)
    let afun : ℝ×ℝ×ℝ → ℝ := fun z => partialY F z.1 z.2.1 z.2.2
    let dfun : ℝ×ℝ×ℝ → ℝ := fun z => partialP F z.1 z.2.1 z.2.2
    have hzC : ContinuousOn zfun (Iic T) := hZc
    have hzM : MapsTo zfun (Iic T) (regularParameterBox ρ ε a b) := hZmap
    have hafun : ContinuousOn afun (regularParameterBox ρ ε a b) := by
      intro z hz
      exact (triple_height_partial_continuousAt F z.1 z.2.1 z.2.2 (hCD z hz)).continuousWithinAt
    have hdfun : ContinuousOn dfun (regularParameterBox ρ ε a b) := by
      intro z hz
      exact (triple_parameter_partial_continuousAt F z.1 z.2.1 z.2.2 (hCD z hz)).continuousWithinAt
    have hAc' : ContinuousOn (afun ∘ zfun) (Iic T) := hafun.comp hzC hzM
    have hDc' : ContinuousOn (dfun ∘ zfun) (Iic T) := hdfun.comp hzC hzM
    have hAc : ContinuousOn A (Iic T) := by
      change ContinuousOn (afun ∘ zfun) (Iic T)
      exact hAc'
    have hDc : ContinuousOn D (Iic T) := by
      change ContinuousOn (dfun ∘ zfun) (Iic T)
      exact hDc'
    have hAT : Continuous AT := hAc.comp_continuous htc (fun t=>show min t T ≤ T from min_le_right _ _)
    have hDT : Continuous DT := hDc.comp_continuous htc (fun t=>show min t T ≤ T from min_le_right _ _)
    have hATneg : ∀ t≤T,AT t≤ -β := fun t _=>hA _ (le_trans (min_le_right t T) hT.le)
    have hATb : ∀ t,|AT t|≤B := fun t=>(hAB _ (le_trans (min_le_right t T) hT.le)).1
    have hDTb : ∀ t≤T,|DT t|≤B := fun t _=>(hAB _ (le_trans (min_le_right t T) hT.le)).2
    have hrem : ∀ e>0,∃ δ>0,∀ h,0 < |h| → |h|<δ → |h|<ρ → ∀ t<T,
      |(Ftime (0+h) t (Y (0+h) t)-Ftime 0 t (Y 0 t))/h -
        (AT t*((Y (0+h) t-Y 0 t)/h)+DT t)|≤e := by
      intro e he
      let e':=e/(L+1)
      have he' : 0<e' := div_pos he (by linarith)
      obtain ⟨δ,hδ,hrem'⟩ := triple_uniform_remainder F ρ ε a b hCD e' he'
      let δ':=min δ (δ/(L+1))
      have hδ' : 0<δ' := lt_min hδ (div_pos hδ (by linarith))
      refine ⟨δ',hδ',?_⟩
      intro h hh hhδ hhρ t ht
      have hhP : h∈P := ⟨(abs_lt.mp hhρ).1.le,(abs_lt.mp hhρ).2.le⟩
      have ht0 : t<0 := lt_trans ht hT
      have hYlip := hLip h hhP 0 hP0 t ht0
      rw [sub_zero] at hYlip
      have hsmall : |Y h t-Y 0 t|<δ := by
        have h1 := (lt_div_iff₀ (show 0<L+1 by linarith)).mp (lt_of_lt_of_le hhδ (min_le_right _ _))
        nlinarith [abs_nonneg h]
      have hrem'' := hrem' 0 hP0 h hhP (ε*Real.exp t) (hu t ht0.le) (Y 0 t) ((hY 0 hP0).1 t ht0.le)
        (Y h t) ((hY h hhP).1 t ht0.le) (by rw [sub_zero]; exact lt_of_lt_of_le hhδ (min_le_left _ _)) hsmall
      rw [sub_zero] at hrem''
      have hEq : e'*(1+L)=e := by unfold e'; field_simp [show L+1≠0 by linarith]; ring
      have hBd : e'*(|h|+|Y h t-Y 0 t|)≤e*|h| := by
        calc e'*(|h|+|Y h t-Y 0 t|)≤e'*(|h|+L*|h|) := mul_le_mul_of_nonneg_left (add_le_add_right hYlip _) he'.le
             _ = e*|h| := by rw [←hEq]; ring
      have hh0 : h≠0 := abs_pos.mp hh
      simp only [zero_add,Ftime,AT,DT,min_eq_left ht.le]
      have heq : (F (h,ε*Real.exp t,Y h t)-F (0,ε*Real.exp t,Y 0 t))/h -
        (partialY F 0 (ε*Real.exp t) (Y 0 t)*((Y h t-Y 0 t)/h)+partialP F 0 (ε*Real.exp t) (Y 0 t)) =
        (F (h,ε*Real.exp t,Y h t)-F (0,ε*Real.exp t,Y 0 t)-
          (partialP F 0 (ε*Real.exp t) (Y 0 t)*h+partialY F 0 (ε*Real.exp t) (Y 0 t)*(Y h t-Y 0 t)))/h := by field_simp [hh0]; ring
      rw [heq,abs_div]
      exact (div_le_iff₀ hh).mpr (le_trans hrem'' hBd)
    have hY' : ∀ h,|h|<ρ → ∀ t<T,HasDerivAt (Y (0+h)) (Ftime (0+h) t (Y (0+h) t)) t := by
      intro h hh t ht
      simp only [zero_add,Ftime]
      exact (hY h ⟨(abs_lt.mp hh).1.le,(abs_lt.mp hh).2.le⟩).2 t (lt_trans ht hT)
    have hLip' : ∀ h,|h|<ρ → ∀ t<T,|Y (0+h) t-Y 0 t|≤L*|h| := by
      intro h hh t ht
      simpa only [zero_add,sub_zero] using hLip h ⟨(abs_lt.mp hh).1.le,(abs_lt.mp hh).2.le⟩ 0 hP0 t (lt_trans ht hT)
    obtain ⟨v,hv,hvd,hvp⟩ := ancient_parameter_family_differentiable Ftime Y AT DT 0 T β L B ρ B
      hβ hρ hL hB hB hAT hDT hATneg hATb hDTb hY' (fun t ht=>(hY 0 hP0).2 t (lt_trans ht hT)) hLip' hrem
    exact ⟨v,hv,hvp,fun t ht=>by simpa only [AT,DT,min_eq_left ht.le] using hvd t ht⟩
  let V:=fun t=>deriv (fun p=>Y p t) 0
  have hV (t : ℝ) (ht : t<0) : ∃ T<0,t<T := ⟨t/2,by linarith,by linarith⟩
  have hVder : ∀ t<0,HasDerivAt (fun p=>Y p t) (V t) 0 := by
    intro t ht
    obtain ⟨T,hT,htT⟩ := hV t ht
    obtain ⟨v,_,hvp,_⟩ := hLocal T hT
    have hh:=hvp t htT
    unfold V
    rw [hh.deriv]
    exact hh
  refine ⟨V,B/β+1,by linarith [div_nonneg hB hβ.le],?_,hVder,?_⟩
  · intro t ht
    obtain ⟨T,hT,htT⟩ := hV t ht
    obtain ⟨v,hv,hvp,_⟩ := hLocal T hT
    unfold V
    rw [(hvp t htT).deriv]
    exact hv t htT.le
  · intro t ht
    obtain ⟨T,hT,htT⟩ := hV t ht
    obtain ⟨v,_,hvp,hvd⟩ := hLocal T hT
    have he : V=ᶠ[𝓝 t] v := by
      filter_upwards [Iio_mem_nhds htT] with u hu
      exact (hvp u hu).deriv
    have hh := (hvd t htT).congr_of_eventuallyEq he
    rw [he.eq_of_nhds]
    exact hh

end
end ViramelisIV
#print axioms ViramelisIV.triple_ancient_derivative
