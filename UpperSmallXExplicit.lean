module
public import LowerNoWallClassification

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem upper_small_x_forces_exit_explicit (x m : ℝ→ℝ) (s b H c k η u : ℝ)
    (hb : 0<b ∧ b<1) (hu : b<u ∧ u<1) (hη : 0<η) (hk : 0<k)
    (hd : 1/2-k*b<0)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t)
    (hmd : ∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) :
    let d:=(k*b-1/2)/2
    let U:=(u+1)/2
    let D:=η*b*(1-U)*d
    let τ:=2/D
    let L:=|H|+|c|+1
    let ε:=d*Real.exp (-L*τ)
    m s≤u → x s<ε → ∃ t≥s,m t≤b := by
  dsimp only
  let d:=(k*b-1/2)/2
  have hd0 : 0<d := by unfold d; linarith
  let U:=(u+1)/2
  have huU : u<U := by unfold U; linarith [hu.2]
  have hU1 : U<1 := by unfold U; linarith [hu.2]
  let D:=η*b*(1-U)*d
  have hD : 0<D := mul_pos (mul_pos (mul_pos hη hb.1) (sub_pos.mpr hU1)) hd0
  let τ:=2/D
  have hτ : 0<τ := div_pos (by norm_num) hD
  let L:=|H|+|c|+1
  have hL : 0<L := by unfold L; positivity
  let ε:=d*Real.exp (-L*τ)
  intro hm0 hx0
  change x s<ε at hx0
  by_contra hn
  push Not at hn
  let V:=fun t=>Real.exp (-L*(t-s))*x t
  have hVd : ∀ t≥s,HasDerivAt V (Real.exp (-L*(t-s))*(activeXVel b H c (x t) (m t)-L*x t)) t := by
    intro t ht
    have hh := ((((hasDerivAt_id t).sub_const s).const_mul (-L)).exp).mul (hxd t ht)
    convert hh using 1
    · rfl
    · simp
      ring
  have hxGrow : ∀ t≥s,activeXVel b H c (x t) (m t)≤L*x t := by
    intro t ht
    have hX : 0≤X (x t) ∧ X (x t)≤x t := by
      unfold X
      exact ⟨mul_nonneg (hstate t ht).1.1.le (sub_nonneg.mpr (hstate t ht).1.2.le),
        mul_le_of_le_one_right (hstate t ht).1.1.le (by linarith [(hstate t ht).1.1])⟩
    have hF : activeF b H c (m t)≤L := by
      unfold activeF L
      nlinarith [sq_nonneg (m t-b),le_abs_self H,neg_le_abs c]
    unfold activeXVel
    calc
      _≤X (x t)*L := mul_le_mul_of_nonneg_left hF hX.1
      _≤L*x t := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hX.2 hL.le
  let T:=s+τ
  have hT : s<T := by unfold T; linarith
  have hxBound : ∀ t∈Icc s T,x t<d := by
    intro t ht
    have hh := path_monotone (fun u=>-V u)
      (fun u=> -(Real.exp (-L*(u-s))*(activeXVel b H c (x u) (m u)-L*x u))) s
      (fun u hu=>(hVd u hu).neg) (fun u hu=>neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hxGrow u hu)))) s t le_rfl ht.1
    have hVs : V s=x s := by simp [V]
    rw [hVs] at hh
    have hVt : V t<ε := by linarith
    have hxE := mul_lt_mul_of_pos_left hVt (Real.exp_pos (L*(t-s)))
    have hLhs : Real.exp (L*(t-s))*V t=x t := by
      unfold V
      rw [←mul_assoc,←Real.exp_add]
      have he : L*(t-s)+ -L*(t-s)=0 := by ring
      rw [he,Real.exp_zero,one_mul]
    rw [hLhs] at hxE
    have hxrhs : Real.exp (L*(t-s))*ε≤d := by
      unfold ε
      rw [mul_comm d,←mul_assoc,←Real.exp_add]
      have he : L*(t-s)+ -L*τ≤0 := by
        have h := mul_le_mul_of_nonneg_left (show t-s≤τ by unfold T at ht; linarith [ht.2]) hL.le
        linarith
      exact mul_le_of_le_one_left hd0.le (Real.exp_le_one_iff.mpr he)
    exact lt_of_lt_of_le hxE hxrhs
  have hB (t : ℝ) (ht : t∈Icc s T) : activeB b k (x t) (m t)≤ -d := by
    have h1 := mul_nonneg (hstate t ht.1).1.1.le (show 0≤1-(m t-b) by linarith [(hstate t ht.1).2.2,hb.1])
    have h2 := mul_le_mul_of_nonneg_left (hn t ht.1).le hk.le
    have h3 := hxBound t ht
    unfold activeB d at *
    nlinarith
  have hstay : ∀ t∈Icc s T,m t<U := by
    intro t ht
    have hu := positive_crossing_impossible_interval (fun z=>-m z) s t (-U) ht.1
      (fun z hz=>(hmd z hz.1).neg.continuousAt.continuousWithinAt)
      (by linarith [hm0,huU]) (by
        intro z hz hzero
        have hh := hB z ⟨hz.1,le_trans hz.2 ht.2⟩
        have hM : 0<η*M (m z) := mul_pos hη (mul_pos (hstate z hz.1).2.1 (sub_pos.mpr (hstate z hz.1).2.2))
        have hv : activeMVel b η k (x z) (m z)<0 := by unfold activeMVel; exact mul_neg_of_pos_of_neg hM (by linarith)
        exact ⟨-activeMVel b η k (x z) (m z),by linarith,(hmd z hz.1).neg⟩)
    linarith
  have hv : ∀ t∈Icc s T,activeMVel b η k (x t) (m t)≤ -D := by
    intro t ht
    have hm : b*(1-U)≤M (m t) := by
      unfold M
      exact mul_le_mul (hn t ht.1).le (by linarith [hstay t ht]) (sub_nonneg.mpr hU1.le) (hstate t ht.1).2.1.le
    have hM0 : 0≤M (m t) := mul_nonneg (hstate t ht.1).2.1.le (sub_nonneg.mpr (hstate t ht.1).2.2.le)
    have h1 := mul_le_mul_of_nonneg_left (hB t ht) (mul_nonneg hη.le hM0)
    have h2 := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hm hη.le) (neg_nonpos.mpr hd0.le)
    unfold D activeMVel
    linarith
  have he := right_deriv_upper_bound m (fun t=>activeMVel b η k (x t) (m t)) s T (-D) hT.le
    (fun z hz=>(hmd z hz.1).continuousAt.continuousWithinAt)
    (fun z hz=>(hmd z hz.1.le).hasDerivWithinAt)
    (fun z hz=>hv z ⟨hz.1.le,hz.2.le⟩)
  have hprod : (-D)*(T-s)= -2 := by unfold T τ; field_simp [hD.ne']; ring
  rw [hprod] at he
  linarith [(hstate T hT.le).2.1,(hstate s le_rfl).2.2]

end
end ViramelisIV
#print axioms ViramelisIV.upper_small_x_forces_exit_explicit
