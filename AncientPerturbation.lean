module
public import AncientContraction

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ancient_forced_dissipation_bound (d : ℝ→ℝ) (T β C U : ℝ)
    (hβ : 0<β) (hbound : ∀ t<T,d t≤U)
    (hder : ∀ t<T,∃ v,HasDerivAt d v t ∧ v≤ -β*(d t-C)) :
    ∀ t<T,d t≤C := by
  intro t ht
  let p:=fun s=>Real.exp (β*s)*(d s-C)
  have hD (s : ℝ) (hs : s<T) : ∃ v≤0,HasDerivAt p v s := by
    obtain ⟨v,hv,hvle⟩ := hder s hs
    have hh := (((hasDerivAt_id s).const_mul β).exp).mul (hv.sub_const C)
    refine ⟨Real.exp (β*s)*(β*(d s-C)+v),mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith),?_⟩
    convert hh using 1
    · rfl
    · simp only [id_eq,mul_one]; ring
  have hanti : ∀ s<t,p t≤p s := by
    intro s hs
    have hcont : ContinuousOn p (Icc s t) := by
      intro u hu
      obtain ⟨v,_,hv⟩ := hD u (lt_of_le_of_lt hu.2 ht)
      exact hv.continuousAt.continuousWithinAt
    have hh := antitoneOn_of_hasDerivWithinAt_nonpos (f':=deriv p) (convex_Icc s t) hcont
      (fun u hu=>by
        rw [interior_Icc] at hu
        obtain ⟨v,_,hv⟩ := hD u (lt_trans hu.2 ht)
        rw [hv.deriv]
        exact hv.hasDerivWithinAt)
      (fun u hu=>by
        rw [interior_Icc] at hu
        obtain ⟨v,hv,hvd⟩ := hD u (lt_trans hu.2 ht)
        rwa [hvd.deriv])
    exact hh ⟨le_rfl,hs.le⟩ ⟨hs.le,le_rfl⟩ hs.le
  have hlim : Tendsto (fun s:ℝ=>Real.exp (β*s)*(U-C)) atBot (𝓝 0) := by
    have h : Tendsto (fun s:ℝ=>β*s) atBot atBot := by
      apply Filter.tendsto_atBot.mpr
      intro r
      filter_upwards [eventually_le_atBot (r/β)] with s hs
      nlinarith [(le_div_iff₀ hβ).mp hs]
    simpa only [Function.comp_apply,zero_mul] using (Real.tendsto_exp_atBot.comp h).mul_const (U-C)
  have hle : p t≤0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_lt_atBot t] with s hs
    exact le_trans (hanti s hs) (mul_le_mul_of_nonneg_left (sub_le_sub_right (hbound s (lt_trans hs ht)) C) (Real.exp_pos _).le)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hle (Real.exp_pos _))

theorem ancient_perturbation_bound (y z : ℝ→ℝ) (F G : ℝ→ℝ→ℝ) (T a b β e : ℝ)
    (_hab : a<b) (hβ : 0<β) (he : 0≤e)
    (hstate : ∀ t<T,y t∈Icc a b ∧ z t∈Icc a b)
    (hdy : ∀ t<T,HasDerivAt y (F t (y t)) t)
    (hdz : ∀ t<T,HasDerivAt z (G t (z t)) t)
    (hcontract : ∀ t<T,∀ p∈Icc a b,∀ q∈Icc a b,(p-q)*(F t p-F t q)≤ -β*(p-q)^2)
    (hclose : ∀ t<T,∀ p∈Icc a b,|F t p-G t p|≤e) :
    ∀ t<T,|y t-z t|≤e/β := by
  let d:=fun t=>(y t-z t)^2
  have hbound : ∀ t<T,d t≤(b-a)^2 := by
    intro t ht
    have hh := hstate t ht
    unfold d
    nlinarith [mul_nonneg (show 0≤b-a-(y t-z t) by linarith [hh.1.1,hh.1.2,hh.2.1,hh.2.2])
      (show 0≤b-a+(y t-z t) by linarith [hh.1.1,hh.1.2,hh.2.1,hh.2.2])]
  have hder : ∀ t<T,∃ v,HasDerivAt d v t ∧ v≤ -β*(d t-(e/β)^2) := by
    intro t ht
    let u:=y t-z t
    have hh := hstate t ht
    have h1:=hcontract t ht (y t) hh.1 (z t) hh.2
    have h2 : u*(F t (z t)-G t (z t))≤|u| * e := by
      have hh' := mul_le_mul_of_nonneg_left (hclose t ht (z t) hh.2) (abs_nonneg u)
      exact le_trans (le_abs_self _) (by rwa [abs_mul])
    have h3 : 2 * |u| * e≤β*u^2+β*(e/β)^2 := by
      have hh' := mul_nonneg hβ.le (sq_nonneg (|u| - e/β))
      have heq : β*(e/β)=e := by field_simp [hβ.ne']
      have heq' : β*(|u| - e/β)^2=β * |u| ^ 2-2 * |u| * e+β*(e/β)^2 := by
        calc β*(|u| - e/β)^2 = β * |u| ^ 2-2 * |u| * (β*(e/β))+β*(e/β)^2 := by ring
             _ = _ := by rw [heq]
      rw [sq_abs u] at heq'
      linarith
    refine ⟨2*(y t-z t)*(F t (y t)-G t (z t)),?_,?_⟩
    · convert ((hdy t ht).sub (hdz t ht)).pow 2 using 1
      simp only [Pi.sub_apply]
      ring
    · unfold d u at *
      nlinarith only [h1,h2,h3]
  have hD := ancient_forced_dissipation_bound d T β ((e/β)^2) ((b-a)^2) hβ hbound hder
  intro t ht
  have hh := hD t ht
  unfold d at hh
  by_contra hn
  push Not at hn
  have hpos : 0≤e/β := div_nonneg he hβ.le
  have hh' := mul_lt_mul_of_pos_right hn (show 0 < |y t-z t| by linarith)
  nlinarith [sq_abs (y t-z t),mul_le_mul_of_nonneg_left hn.le hpos]

end
end ViramelisIV
#print axioms ViramelisIV.ancient_forced_dissipation_bound
#print axioms ViramelisIV.ancient_perturbation_bound
