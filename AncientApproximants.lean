module
public import AncientContraction

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem ancient_interval_invariant (F : ℝ→ℝ→ℝ) (y : ℝ→ℝ) (s T a b : ℝ)
    (_hs : s≤T) (hstart : y s∈Ioo a b)
    (hwall : ∀ t≤T,0<F t a ∧ F t b<0)
    (hc : Continuous y) (hd : ∀ t,HasDerivAt y (F t (y t)) t) :
    ∀ t∈Icc s T,y t∈Ioo a b := by
  intro t ht
  have ha := positive_crossing_impossible_interval y s t a ht.1 hc.continuousOn hstart.1
    (fun z hz he=>⟨F z a,(hwall z (le_trans hz.2 ht.2)).1,by simpa only [he] using hd z⟩)
  have hb := positive_crossing_impossible_interval (fun t=>-y t) s t (-b) ht.1 hc.neg.continuousOn
    (by linarith [hstart.2]) (fun z hz he=>⟨-F z b,neg_pos.mpr (hwall z (le_trans hz.2 ht.2)).2,by
      have hh : y z=b := by linarith
      convert (hd z).neg using 1
      rw [hh]⟩)
  exact ⟨ha,by linarith⟩

theorem ancient_two_solutions_bound (F : ℝ→ℝ→ℝ) (y z : ℝ→ℝ) (s t T a b β : ℝ)
    (hst : s≤t) (htT : t≤T) (_hab : a<b) (hβ : 0<β)
    (hcontract : ∀ u≤T,∀ p∈Icc a b,∀ q∈Icc a b,(p-q)*(F u p-F u q)≤ -β*(p-q)^2)
    (hy : ∀ u∈Icc s t,y u∈Icc a b) (hz : ∀ u∈Icc s t,z u∈Icc a b)
    (hdy : ∀ u∈Icc s t,HasDerivAt y (F u (y u)) u)
    (hdz : ∀ u∈Icc s t,HasDerivAt z (F u (z u)) u) :
    (y t-z t)^2≤(b-a)^2*Real.exp (-2*β*(t-s)) := by
  have hs : s∈Icc s t := ⟨le_rfl,hst⟩
  have hy0 := hy s hs
  have hz0 := hz s hs
  have hstart : (y s-z s)^2≤(b-a)^2 := by
    nlinarith [mul_nonneg (show 0≤b-a-(y s-z s) by linarith [hy0.1,hy0.2,hz0.1,hz0.2])
      (show 0≤b-a+(y s-z s) by linarith [hy0.1,hy0.2,hz0.1,hz0.2])]
  apply ancient_contraction_bound y z s t β ((b-a)^2) hst hβ (sq_nonneg _) hstart
  · have hcy : ContinuousOn y (Icc s t) := fun u hu=>(hdy u hu).continuousAt.continuousWithinAt
    have hcz : ContinuousOn z (Icc s t) := fun u hu=>(hdz u hu).continuousAt.continuousWithinAt
    exact (hcy.sub hcz).pow 2
  · intro u hu
    have hh := hcontract u (le_trans hu.2 htT) (y u) (hy u hu) (z u) (hz u hu)
    refine ⟨2*(y u-z u)*(F u (y u)-F u (z u)),?_,by nlinarith⟩
    convert ((hdy u hu).sub (hdz u hu)).pow 2 using 1
    simp only [Pi.sub_apply]
    ring

theorem ancient_approximants_have_limit (F : ℝ→ℝ→ℝ) (Y : ℕ→ℝ→ℝ) (T a b β y0 : ℝ)
    (hab : a<b) (hβ : 0<β) (hy0 : y0∈Ioo a b)
    (hwall : ∀ t≤T,0<F t a ∧ F t b<0)
    (hcontract : ∀ u≤T,∀ p∈Icc a b,∀ q∈Icc a b,(p-q)*(F u p-F u q)≤ -β*(p-q)^2)
    (hY : ∀ j,Y j (T-(j:ℝ))=y0 ∧ ∀ t,HasDerivAt (Y j) (F t (Y j t)) t) :
    ∃ y : ℝ→ℝ,∀ t≤T, y t∈Icc a b ∧ Tendsto (fun j=>Y j t) atTop (𝓝 (y t)) := by
  have hInv : ∀ (j : ℕ) (t : ℝ),t∈Icc (T-(j:ℝ)) T → Y j t∈Icc a b := by
    intro j t ht
    apply Ioo_subset_Icc_self
    exact ancient_interval_invariant F (Y j) (T-(j:ℝ)) T a b (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (by rw [(hY j).1]; exact hy0)
      hwall (continuous_iff_continuousAt.mpr fun t=>((hY j).2 t).continuousAt) (hY j).2 t ht
  have hex : ∀ t≤T,∃ v∈Icc a b,Tendsto (fun j=>Y j t) atTop (𝓝 v) := by
    intro t ht
    have hCauchy : CauchySeq (fun j=>Y j t) := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      let C:= (b-a)^2
      have hlim : Tendsto (fun r:ℝ=>C*Real.exp (-2*β*(t-(T-r)))) atTop (𝓝 0) := by
        have hh : Tendsto (fun r:ℝ=>-2*β*(t-(T-r))) atTop atBot := by
          apply Filter.tendsto_atBot.mpr
          intro r
          filter_upwards [eventually_ge_atTop (T-t-r/(2*β))] with u hu
          have he : r/(2*β)*(2*β)=r := div_mul_cancel₀ _ (by positivity)
          nlinarith
        simpa only [mul_zero,Function.comp_apply] using (Real.tendsto_exp_atBot.comp hh).const_mul C
      obtain ⟨M,hM⟩ := eventually_atTop.mp (hlim (Iio_mem_nhds (show (0:ℝ)<ε^2 from sq_pos_of_pos hε)))
      obtain ⟨N,hN⟩ := exists_nat_gt (max M (T-t))
      refine ⟨N,?_⟩
      intro j hj i hi
      let r:=max (T-(j:ℝ)) (T-(i:ℝ))
      have hj' : (N:ℝ) ≤ j := by exact_mod_cast hj
      have hi' : (N:ℝ) ≤ i := by exact_mod_cast hi
      have hr : r≤t := max_le (by linarith [le_max_right M (T-t)]) (by linarith [le_max_right M (T-t)])
      have hr' : r≤T-(N:ℝ) := max_le (by linarith) (by linarith)
      have hh := ancient_two_solutions_bound F (Y j) (Y i) r t T a b β hr ht hab hβ hcontract
        (fun u hu=>hInv j u ⟨le_trans (le_max_left _ _) hu.1,le_trans hu.2 ht⟩)
        (fun u hu=>hInv i u ⟨le_trans (le_max_right _ _) hu.1,le_trans hu.2 ht⟩)
        (fun u _=>(hY j).2 u) (fun u _=>(hY i).2 u)
      have hle : C*Real.exp (-2*β*(t-r))≤C*Real.exp (-2*β*(t-(T-(N:ℝ)))) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (sq_nonneg _)
        nlinarith
      have hsmall := hM (N:ℝ) (le_trans (le_max_left _ _) hN.le)
      rw [Real.dist_eq]
      have hsq : (Y j t-Y i t)^2<ε^2 := lt_of_le_of_lt (hh.trans hle) hsmall
      by_contra hn
      push Not at hn
      have hh' := mul_le_mul hn hn hε.le (abs_nonneg (Y j t-Y i t))
      nlinarith [sq_abs (Y j t-Y i t)]
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hvMem : v∈Icc a b := by
      apply isClosed_Icc.mem_of_tendsto hv
      have he : ∀ᶠ j : ℕ in atTop,(T-(j:ℝ))≤t := by
        obtain ⟨N,hN⟩ := exists_nat_gt (T-t)
        filter_upwards [eventually_ge_atTop N] with j hj
        have hh : (N:ℝ)≤j := by exact_mod_cast hj
        linarith
      filter_upwards [he] with j hj
      exact hInv j t ⟨hj,ht⟩
    exact ⟨v,hvMem,hv⟩
  choose v hv using hex
  let y:=fun t=>if h:t≤T then v t h else y0
  exact ⟨y,fun t ht=>by simpa only [y,dite_eq_left ht] using hv t ht⟩

end
end ViramelisIV
#print axioms ViramelisIV.ancient_interval_invariant
#print axioms ViramelisIV.ancient_two_solutions_bound
#print axioms ViramelisIV.ancient_approximants_have_limit
