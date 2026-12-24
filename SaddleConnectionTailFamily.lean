module
public import SaddleFullParameterVariation
public import SaddleConnectionMatches
public import SaddleActualTail
public import SaddlePhysicalRhs

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem saddle_tail_limit (u V σ E g : ℝ→ℝ) (n' B g0 S : ℝ)
    (hB : 0≤B)
    (hu : Tendsto u atTop (𝓝 0)) (hE : Tendsto E atTop (𝓝 0))
    (hg : Tendsto g atTop (𝓝 g0))
    (hV : ∀ t≥S,|V (σ t)|≤B) :
    Tendsto (fun t=>-E t*g t*(n'-u t*V (σ t))) atTop (𝓝 0) := by
  have hp : Tendsto (fun t=>u t*V (σ t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    have hh := Metric.tendsto_nhds.mp hu (e/(B+1)) (div_pos he (by linarith))
    filter_upwards [hh,eventually_ge_atTop S] with t ht htS
    rw [Real.dist_eq,sub_zero] at ht ⊢
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hV t htS) (abs_nonneg (u t))
    have h2 := (lt_div_iff₀ (show 0<B+1 by linarith)).mp ht
    nlinarith [abs_nonneg (u t)]
  have hh := (hE.neg.mul hg).mul (hp.const_sub n')
  simpa only [neg_zero,zero_mul,sub_zero] using hh

theorem saddle_connection_tail_family
    (x m E : ℝ→ℝ) (a b l H c k η κ χ : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<shootingN a k ∧ shootingN a k<b)
    (hab : 2*b=1+a) (hk : k<shootingK0 b) (hk1 : k<1)
    (hη : 0<η) (hf : activeF b H c l=0)
    (hcx : Continuous x) (hcm : Continuous m)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a (shootingN a k))
    (hxd : ∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (shootingW b k x m t) t)
    (hw : ∀ t>0,0<shootingW b k x m t)
    (hxlim : Tendsto x atTop (𝓝 1)) (hmlim : Tendsto m atTop (𝓝 (shootingN a k)))
    (hEd : ∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t)
    (hElim : Tendsto E atTop (𝓝 0)) :
    let n:=shootingN a k
    let F:=saddleFamilyField a b H c k η κ χ
    ∃ (S ρ ε L : ℝ) (Y : ℝ→ℝ→ℝ) (V : ℝ→ℝ),0<S ∧ 0<ρ ∧ 0<ε ∧ 0≤L ∧
      (∀ p,|p|<ρ → ∀ t<0,HasDerivAt (Y p) (F (p,ε*Real.exp t,Y p t)) t) ∧
      (∀ p,|p|<ρ → ∀ t<0,|Y p t-Y 0 t|≤L*|p|) ∧
      (∀ t<0,HasDerivAt (fun p=>Y p t) (V t) 0) ∧
      (∀ t≥S,1-x t<ε ∧ 0<shootingG b H c η (m t) ∧
        (n-m t)/(1-x t)=Y 0 (Real.log ((1-x t)/ε)) ∧
        ContDiffAt ℝ 1 F (0,1-x t,Y 0 (Real.log ((1-x t)/ε)))) ∧
      (∀ t≥S,HasDerivAt (fun s=>-E s*shootingG b H c η (m s)*
        (a*κ/(2*(1-k)^2)-(1-x s)*V (Real.log ((1-x s)/ε))))
        (E t*(-χ*(shootingF b k (m t)-x t)/(η*M (m t)*(b-m t))+
          κ*shootingG b H c η (m t)*shootingH b (m t))) t) ∧
      Tendsto (fun s=>-E s*shootingG b H c η (m s)*
        (a*κ/(2*(1-k)^2)-(1-x s)*V (Real.log ((1-x s)/ε)))) atTop (𝓝 0) := by
  dsimp only
  let n:=shootingN a k
  let F:=saddleFamilyField a b H c k η κ χ
  have hn : 0<n ∧ n<b := ⟨by linarith [ha.1,ha.2,hl.1],hl.2⟩
  have hg : 0<shootingG b H c η n :=
    (shooting_g_sign b H c η n l hb hη hn ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩ hf).2.1.mpr hl.1
  have hFn : shootingF b k n=1 := shooting_N_nullcline_exact a b k hb.1 hk1 hab hn.2
  obtain ⟨ρ,ε,r,hρ,hε,hε1,hr,hr0,Y,V,B,L,β,hL,hβ,hCD,hLip,hcon,hY,hB,hVB,hVp,hVd⟩ :=
    saddle_full_parameter_variation_exists a b H c k η κ χ hb hk hk1 hn hη hg
  have hp0 : (0:ℝ)∈Icc (-ρ) ρ := ⟨by linarith,hρ.le⟩
  have hY0d : ∀ t<0,HasDerivAt (Y 0) (saddleRegularField b n H c k η (ε*Real.exp t) (Y 0 t)) t := by
    intro t ht
    have hh := (hY 0 hp0).2 t ht
    rw [saddle_family_base_eq] at hh
    exact hh
  have hcon0 : ∀ u∈Icc 0 ε,∀ p∈Icc (1/(shootingSlope b k n+shootingG b H c η n)-r)
      (1/(shootingSlope b k n+shootingG b H c η n)+r),∀ q∈Icc (1/(shootingSlope b k n+shootingG b H c η n)-r)
      (1/(shootingSlope b k n+shootingG b H c η n)+r),
      (p-q)*(saddleRegularField b n H c k η u p-saddleRegularField b n H c k η u q)≤ -β*(p-q)^2 := by
    intro u hu p hp q hq
    have hh := hcon 0 hp0 u hu p hp q hq
    simpa only [saddle_family_base_eq] using hh
  obtain ⟨s,hs,hmatch⟩ := saddle_ancient_matches_connection x m (Y 0) a b l n H c k η ε r
    hb ha hl hk hη hf hFn hε hr hcx hcm hstate hxd hmd hw hxlim hmlim (hY 0 hp0).1 hY0d β hβ hcon0
  have huL : Tendsto (fun t=>1-x t) atTop (𝓝 0) := by simpa only [sub_self] using hxlim.const_sub 1
  have hgL : Tendsto (fun t=>shootingG b H c η (m t)) atTop (𝓝 (shootingG b H c η n)) :=
    (shootingG_height_differentiable b H c η n hb hn hη).continuousAt.tendsto.comp hmlim
  have he1 : ∀ᶠ t in atTop,1-x t<ε := huL (Iio_mem_nhds hε)
  have he2 : ∀ᶠ t in atTop,0<shootingG b H c η (m t) := hgL (Ioi_mem_nhds hg)
  obtain ⟨S,hS⟩ := eventually_atTop.mp (he1.and he2)
  let T:=max 1 (max s S)
  have hT : 0<T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hts (t : ℝ) (ht : T≤t) : s≤t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htS (t : ℝ) (ht : T≤t) : S≤t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have ht0 (t : ℝ) (ht : T≤t) : 0≤t := le_trans hT.le ht
  have htlog (t : ℝ) (ht : T≤t) : Real.log ((1-x t)/ε)<0 :=
    Real.log_neg (div_pos (sub_pos.mpr (hstate t (ht0 t ht)).1.2) hε) ((div_lt_iff₀ hε).mpr (by simpa using (hS t (htS t ht)).1))
  have hCDt (t : ℝ) (ht : T≤t) : ContDiffAt ℝ 1 F (0,1-x t,Y 0 (Real.log ((1-x t)/ε))) :=
    hCD _ ⟨hp0,⟨sub_nonneg.mpr (hstate t (ht0 t ht)).1.2.le,(hS t (htS t ht)).1.le⟩,
      (hY 0 hp0).1 _ (htlog t ht).le⟩
  refine ⟨T,ρ,ε,L,Y,V,hT,hρ,hε,hL,?_,?_,hVp,?_,?_,?_⟩
  · intro p hp t ht
    exact (hY p (Ioo_subset_Icc_self (abs_lt.mp hp))).2 t ht
  · intro p hp t ht
    simpa only [sub_zero] using hLip p (Ioo_subset_Icc_self (abs_lt.mp hp)) 0 hp0 t ht
  · intro t ht
    exact ⟨(hS t (htS t ht)).1,(hS t (htS t ht)).2,hmatch t (hts t ht),hCDt t ht⟩
  · intro t ht
    have hmv := (hstate t (ht0 t ht)).2
    exact saddle_actual_tail_determinant x m E Y V a b H c k η κ χ ε t hb hab hk1 hn.2 hη hε
      (hstate t (ht0 t ht)).1 (hS t (htS t ht)).1
      ⟨lt_of_lt_of_le ha.1 hmv.1,lt_of_le_of_lt hmv.2 hn.2⟩ (hS t (htS t ht)).2
      (hmatch t (hts t ht)) (hCDt t ht) hVp hVd (hxd t (ht0 t ht)) (hmd t (ht0 t ht)) (hEd t (ht0 t ht))
  · exact saddle_tail_limit (fun t=>1-x t) V (fun t=>Real.log ((1-x t)/ε)) E
      (fun t=>shootingG b H c η (m t)) (a*κ/(2*(1-k)^2)) B (shootingG b H c η n) T
      hB huL hElim hgL (fun t ht=>hVB _ (htlog t ht))

end
end ViramelisIV
#print axioms ViramelisIV.saddle_tail_limit
#print axioms ViramelisIV.saddle_connection_tail_family
