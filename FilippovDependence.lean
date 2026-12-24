module
public import FilippovXVelocityOrder

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

def filippovStabilityConstant (c k η : ℝ) : ℝ :=
  2*(2+|c|+η*(4+2*|k|))

theorem filippov_path_continuous_dependence (a b c k η s : ℝ) (x m B y n C : ℝ→ℝ)
    (ha : 0≤a) (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η)
    (hsol : interiorFilippovAfter a b c k η s x m B)
    (hsol' : interiorFilippovAfter a b c k η s y n C) :
    ∀ t≥s,(y t-x t)^2+(n t-m t)^2 ≤
      Real.exp (filippovStabilityConstant c k η*(t-s))*((y s-x s)^2+(n s-m s)^2) := by
  obtain ⟨hcx,hcm,hstate,hxd,hmd,hB⟩:=hsol
  obtain ⟨hcy,hcn,hstate',hyd,hnd,hC⟩:=hsol'
  let V:=fun t=>(y t-x t)^2+(n t-m t)^2
  let D:=fun t=>2*(y t-x t)*(X (y t)*fullF a c (n t)-X (x t)*fullF a c (m t))+
    2*(n t-m t)*(η*M (n t)*C t-η*M (m t)*B t)
  let L:=filippovStabilityConstant c k η
  let W:=fun t=>Real.exp (-L*t)*V t
  let Wd:=fun t=>Real.exp (-L*t)*(D t-L*V t)
  have hWc : Continuous W := by unfold W V; fun_prop
  have hVd : ∀ t≥s,HasDerivWithinAt V (D t) (Ioi t) t := by
    intro t ht
    have hh := (((hyd t ht).sub (hxd t ht)).pow 2).add (((hnd t ht).sub (hmd t ht)).pow 2)
    convert hh using 1
    simp only [Pi.sub_apply,D]
    ring
  have hWd : ∀ t≥s,HasDerivWithinAt W (Wd t) (Ioi t) t := by
    intro t ht
    have he := ((hasDerivAt_id t).const_mul (-L)).exp.hasDerivWithinAt (s:=Ioi t)
    have hh := he.mul (hVd t ht)
    convert hh using 1
    · rfl
    · simp only [Wd,id,V]
      ring
  have hv : ∀ t≥s,Wd t≤0 := by
    intro t ht
    have hst := hstate t ht
    have hst' := hstate' t ht
    have hx : 0≤x t ∧ x t≤1 := ⟨hst.1.1.le,hst.1.2.le⟩
    have hy : 0≤y t ∧ y t≤1 := ⟨hst'.1.1.le,hst'.1.2.le⟩
    have hm : 0≤m t ∧ m t≤1 := ⟨hst.2.1.le,hst.2.2.le⟩
    have hn : 0≤n t ∧ n t≤1 := ⟨hst'.2.1.le,hst'.2.2.le⟩
    have h1 := full_x_velocity_onesided a c (x t) (y t) (m t) (n t) ha hx hy hm hn
    have h2 := normal_velocity_onesided a b k (x t) (y t) (m t) (n t) (B t) (C t) hab hb hx hy hm hn (hB t ht) (hC t ht)
    have h3 := mul_le_mul_of_nonneg_left h2 hη.le
    have hD : D t≤L*V t := by
      unfold D L V filippovStabilityConstant
      linarith only [h1,h3]
    unfold Wd
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hD)
  intro t ht
  have hh := right_deriv_upper_bound W Wd s t 0 ht hWc.continuousOn
    (fun u hu=>hWd u hu.1.le) (fun u hu=>hv u hu.1.le)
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

theorem filippov_path_global_uniqueness (a b c k η s : ℝ) (x m B y n C : ℝ→ℝ)
    (ha : 0≤a) (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η)
    (hsol : interiorFilippovAfter a b c k η s x m B)
    (hsol' : interiorFilippovAfter a b c k η s y n C)
    (hx : x s=y s) (hm : m s=n s) :
    ∀ t≥s,x t=y t ∧ m t=n t := by
  intro t ht
  have h := filippov_path_continuous_dependence a b c k η s x m B y n C ha hab hb hη hsol hsol' t ht
  rw [hx,hm] at h
  simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero,mul_zero] at h
  constructor <;> nlinarith [sq_nonneg (y t-x t),sq_nonneg (n t-m t)]

end
end ViramelisIV
#print axioms ViramelisIV.filippov_path_continuous_dependence
#print axioms ViramelisIV.filippov_path_global_uniqueness
