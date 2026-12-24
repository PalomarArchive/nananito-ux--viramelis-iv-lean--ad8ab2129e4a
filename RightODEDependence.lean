module
public import FilippovLocalAttraction
public import ClampedODE

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem right_lipschitz_ode_dependence (F : ℝ×ℝ→ℝ×ℝ) (K : NNReal)
    (x m y n : ℝ→ℝ) (s T : ℝ)
    (hLip : LipschitzWith K F)
    (hcx : Continuous x) (hcm : Continuous m) (hcy : Continuous y) (hcn : Continuous n)
    (hxd : ∀ t∈Ioo s T,HasDerivWithinAt x (F (x t,m t)).1 (Ioi t) t)
    (hmd : ∀ t∈Ioo s T,HasDerivWithinAt m (F (x t,m t)).2 (Ioi t) t)
    (hyd : ∀ t∈Ioo s T,HasDerivWithinAt y (F (y t,n t)).1 (Ioi t) t)
    (hnd : ∀ t∈Ioo s T,HasDerivWithinAt n (F (y t,n t)).2 (Ioi t) t) :
    ∀ t∈Icc s T,(x t-y t)^2+(m t-n t)^2 ≤ Real.exp (4*(K:ℝ)*(t-s))*((x s-y s)^2+(m s-n s)^2) := by
  let V:=fun t=>(x t-y t)^2+(m t-n t)^2
  let D:=fun t=>2*(x t-y t)*((F (x t,m t)).1-(F (y t,n t)).1)+2*(m t-n t)*((F (x t,m t)).2-(F (y t,n t)).2)
  let L:=(4:ℝ)*(K:ℝ)
  let W:=fun t=>Real.exp (-L*t)*V t
  let Wd:=fun t=>Real.exp (-L*t)*(D t-L*V t)
  have hVc : Continuous V := by unfold V; fun_prop
  have hWc : Continuous W := by unfold W; fun_prop
  have hVd : ∀ t∈Ioo s T,HasDerivWithinAt V (D t) (Ioi t) t := by
    intro t ht
    have hh := (((hxd t ht).sub (hyd t ht)).pow 2).add (((hmd t ht).sub (hnd t ht)).pow 2)
    convert hh using 1
    simp only [Pi.sub_apply, D]
    ring
  have hWd : ∀ t∈Ioo s T,HasDerivWithinAt W (Wd t) (Ioi t) t := by
    intro t ht
    have he := ((hasDerivAt_id t).const_mul (-L)).exp.hasDerivWithinAt (s:=Ioi t)
    have hh := he.mul (hVd t ht)
    convert hh using 1
    · rfl
    · simp only [Wd, id, V]
      ring
  have hv : ∀ t∈Ioo s T,Wd t≤0 := by
    intro t _
    have h := hLip.dist_le_mul (x t,m t) (y t,n t)
    rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq] at h
    let A:=|x t-y t|
    let B:=|m t-n t|
    have hAB : max A B≤A+B := max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    have hF1 : |(F (x t,m t)).1-(F (y t,n t)).1|≤(K:ℝ)*(A+B) :=
      le_trans (le_max_left _ _) (le_trans h (mul_le_mul_of_nonneg_left hAB K.coe_nonneg))
    have hF2 : |(F (x t,m t)).2-(F (y t,n t)).2|≤(K:ℝ)*(A+B) :=
      le_trans (le_max_right _ _) (le_trans h (mul_le_mul_of_nonneg_left hAB K.coe_nonneg))
    have h1 : (x t-y t)*((F (x t,m t)).1-(F (y t,n t)).1)≤A*((K:ℝ)*(A+B)) := by
      calc
        _ ≤ |(x t-y t)*((F (x t,m t)).1-(F (y t,n t)).1)| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hF1 (abs_nonneg _)
    have h2 : (m t-n t)*((F (x t,m t)).2-(F (y t,n t)).2)≤B*((K:ℝ)*(A+B)) := by
      calc
        _ ≤ |(m t-n t)*((F (x t,m t)).2-(F (y t,n t)).2)| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hF2 (abs_nonneg _)
    have hD : D t≤2*(K:ℝ)*(A+B)^2 := by unfold D; nlinarith
    have hsum : (A+B)^2≤2*V t := by
      unfold V
      have hh := sq_nonneg (A-B)
      have hA2 : A^2=(x t-y t)^2 := sq_abs _
      have hB2 : B^2=(m t-n t)^2 := sq_abs _
      nlinarith
    have hD' : D t≤L*V t := by
      have hh := mul_le_mul_of_nonneg_left hsum (show 0≤2*(K:ℝ) by positivity)
      unfold L
      nlinarith
    unfold Wd
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hD')
  intro t ht
  have hh := right_deriv_upper_bound W Wd s t 0 ht.1 hWc.continuousOn
    (fun u hu=>hWd u ⟨hu.1,lt_of_lt_of_le hu.2 ht.2⟩) (fun u hu=>hv u ⟨hu.1,lt_of_lt_of_le hu.2 ht.2⟩)
  have hw : W t≤W s := by linarith
  have hp := mul_le_mul_of_nonneg_left hw (Real.exp_pos (L*t)).le
  have hleft : Real.exp (L*t)*W t=V t := by
    unfold W
    rw [←mul_assoc,←Real.exp_add]
    simp
  have hright : Real.exp (L*t)*W s=Real.exp (L*(t-s))*V s := by
    unfold W
    rw [←mul_assoc,←Real.exp_add]
    congr 2
    ring
  rw [hleft,hright] at hp
  exact hp

end
end ViramelisIV
#print axioms ViramelisIV.right_lipschitz_ode_dependence
