module
public import ACFilippovNormalPerturbation

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_normal_lower_threshold (a b c k η s r:ℝ) (x m B:ℝ→ℝ)
    (hb : 0≤b ∧ b≤1) (hk:0≤k) (hη:0<η) (hr:0<r ∧ r<1) (hgap:0<1/2-k*r)
    (hsol:interiorACFilippovAfter a b c k η s x m B)
    (hx:Tendsto x atTop (𝓝 0)) :
    ∀ᶠ t in atTop,r≤m t := by
  let e:ℝ:=(1/2-k*r)/2
  have he:0<e := by unfold e; linarith
  obtain ⟨S,hS,hsmall⟩:=ac_normal_perturbation_small a b c k η s x m B hb hsol hx e he
  obtain ⟨hAc,hdata⟩:=ac_filippov_logit_data a b c k η s x m B hsol
  have hAc' : scalarACAfter (fun t=>logit (m t)) S := fun v w hv hw=>hAc v w (hS.trans hv) hw
  have hDer (v w:ℝ) (hv:S≤v) (hw:v≤w) : ∀ᵐ t ∂volume,t∈Icc v w →
      logit (m t)≤logit r → η*e≤deriv (fun u=>logit (m u)) t := by
    filter_upwards [hdata v w (hS.trans hv) hw,hsmall v w hv hw] with t ht ht'
    intro htI hlog
    have hst:s≤t := hS.trans (hv.trans htI.1)
    have hmr:m t≤r := by
      by_contra hn
      push Not at hn
      exact (not_lt_of_ge hlog) (logit_strictMono_unit hr (hsol.1 t hst).2 hn)
    have hB := abs_le.mp (ht' htI)
    rw [ht htI]
    have hηB : e≤B t := by
      unfold e inactiveB at *
      nlinarith [mul_nonneg hk (sub_nonneg.mpr hmr)]
    exact mul_le_mul_of_nonneg_left hηB hη.le
  have hlog := ac_scalar_eventually_above (fun t=>logit (m t)) S (logit r) (η*e) (mul_pos hη he) hAc' hDer
  filter_upwards [hlog,eventually_ge_atTop s] with t ht hts
  by_contra hn
  push Not at hn
  exact (not_lt_of_ge ht) (logit_strictMono_unit (hsol.1 t hts).2 hr hn)

theorem ac_normal_upper_threshold (a b c k η s r:ℝ) (x m B:ℝ→ℝ)
    (hb : 0≤b ∧ b≤1) (hk:0≤k) (hη:0<η) (hr:0<r ∧ r<1) (hgap:0<k*r-1/2)
    (hsol:interiorACFilippovAfter a b c k η s x m B)
    (hx:Tendsto x atTop (𝓝 0)) :
    ∀ᶠ t in atTop,m t≤r := by
  let e:ℝ:=(k*r-1/2)/2
  have he:0<e := by unfold e; linarith
  obtain ⟨S,hS,hsmall⟩:=ac_normal_perturbation_small a b c k η s x m B hb hsol hx e he
  obtain ⟨hAc,hdata⟩:=ac_filippov_logit_data a b c k η s x m B hsol
  have hAc' : scalarACAfter (fun t=>logit (m t)) S := fun v w hv hw=>hAc v w (hS.trans hv) hw
  have hDer (v w:ℝ) (hv:S≤v) (hw:v≤w) : ∀ᵐ t ∂volume,t∈Icc v w →
      logit r≤logit (m t) → deriv (fun u=>logit (m u)) t≤ -(η*e) := by
    filter_upwards [hdata v w (hS.trans hv) hw,hsmall v w hv hw] with t ht ht'
    intro htI hlog
    have hst:s≤t := hS.trans (hv.trans htI.1)
    have hmr:r≤m t := by
      by_contra hn
      push Not at hn
      exact (not_lt_of_ge hlog) (logit_strictMono_unit (hsol.1 t hst).2 hr hn)
    have hB := abs_le.mp (ht' htI)
    rw [ht htI]
    have hηB : B t≤ -e := by
      unfold e inactiveB at *
      nlinarith [mul_nonneg hk (sub_nonneg.mpr hmr)]
    linarith [mul_le_mul_of_nonneg_left hηB hη.le]
  have hlog := ac_scalar_eventually_below (fun t=>logit (m t)) S (logit r) (η*e) (mul_pos hη he) hAc' hDer
  filter_upwards [hlog,eventually_ge_atTop s] with t ht hts
  by_contra hn
  push Not at hn
  exact (not_lt_of_ge ht) (logit_strictMono_unit hr (hsol.1 t hts).2 hn)

def extinctionM (k:ℝ) : ℝ := if k≤1/2 then 1 else 1/(2*k)

theorem ac_normal_limit_given_x_zero (a b c k η s:ℝ) (x m B:ℝ→ℝ)
    (hb : 0≤b ∧ b≤1) (hk:0≤k) (hη:0<η)
    (hsol:interiorACFilippovAfter a b c k η s x m B)
    (hx:Tendsto x atTop (𝓝 0)) :
    Tendsto m atTop (𝓝 (extinctionM k)) := by
  by_cases hk' : k≤1/2
  · rw [extinctionM,ite_eq_left hk']
    apply tendsto_order.mpr
    constructor
    · intro y hy
      let r:=(max y 0+1)/2
      have hy0 : max y 0<1 := max_lt hy (by norm_num)
      have hr : 0<r ∧ r<1 := by unfold r; constructor <;> linarith [le_max_right y 0]
      have hgap:0<1/2-k*r := by
        have h1:=mul_le_mul_of_nonneg_right hk' hr.1.le
        linarith [h1,hr.2]
      filter_upwards [ac_normal_lower_threshold a b c k η s r x m B hb hk hη hr hgap hsol hx] with t ht
      exact lt_of_lt_of_le (by unfold r; linarith [le_max_left y 0]) ht
    · intro y hy
      filter_upwards [eventually_ge_atTop s] with t ht
      exact lt_trans (hsol.1 t ht).2.2 hy
  · rw [extinctionM,ite_eq_right hk']
    let e:ℝ:=1/(2*k)
    have hk0:0<k := by linarith [lt_of_not_ge hk']
    have he:0<e ∧ e<1 := ⟨by unfold e; positivity,(div_lt_one (by positivity)).mpr (by linarith [lt_of_not_ge hk'])⟩
    have hke:k*e=1/2 := by unfold e; field_simp [hk0.ne']
    change Tendsto m atTop (𝓝 e)
    apply tendsto_order.mpr
    constructor
    · intro y hy
      let r:=(max y 0+e)/2
      have hmax:max y 0<e := max_lt hy he.1
      have hr0:r>0 := by unfold r; linarith [le_max_right y 0,he.1]
      have hre:r<e := by unfold r; linarith
      have hgap:0<1/2-k*r := by nlinarith [mul_pos hk0 (sub_pos.mpr hre)]
      filter_upwards [ac_normal_lower_threshold a b c k η s r x m B hb hk hη ⟨hr0,lt_trans hre he.2⟩ hgap hsol hx] with t ht
      exact lt_of_lt_of_le (by unfold r; linarith [le_max_left y 0]) ht
    · intro y hy
      let r:=(e+min y 1)/2
      have hmin:e<min y 1 := lt_min hy he.2
      have hre:e<r := by unfold r; linarith
      have hr1:r<1 := by unfold r; linarith [min_le_right y 1,he.2]
      have hgap:0<k*r-1/2 := by nlinarith [mul_pos hk0 (sub_pos.mpr hre)]
      filter_upwards [ac_normal_upper_threshold a b c k η s r x m B hb hk hη ⟨lt_trans he.1 hre,hr1⟩ hgap hsol hx] with t ht
      exact lt_of_le_of_lt ht (by unfold r; linarith [min_le_left y 1])

end
end ViramelisIV
#print axioms ViramelisIV.ac_normal_lower_threshold
#print axioms ViramelisIV.ac_normal_upper_threshold
#print axioms ViramelisIV.ac_normal_limit_given_x_zero
