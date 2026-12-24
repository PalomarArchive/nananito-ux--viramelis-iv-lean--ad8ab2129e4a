module
public import FilippovDependence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section


open Set Filter MeasureTheory
namespace ViramelisIV
noncomputable section

def interiorACFilippovAfter (a b c k η s : ℝ) (x m B : ℝ→ℝ) : Prop :=
  (∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1)) ∧
  ∀ T≥s,AbsolutelyContinuousOnInterval x s T ∧ AbsolutelyContinuousOnInterval m s T ∧
    ∀ᵐ t ∂volume,t∈Icc s T →
      HasDerivAt x (X (x t)*fullF a c (m t)) t ∧
      HasDerivAt m (η*M (m t)*B t) t ∧ fullFilippovNormal a b k (x t) (m t) (B t)

theorem ac_nonincreasing_endpoint (f : ℝ→ℝ) (s t : ℝ) (ht : s≤t)
    (hf : AbsolutelyContinuousOnInterval f s t)
    (hd : ∀ᵐ u ∂volume,u∈Icc s t → deriv f u≤0) :
    f t≤f s := by
  have h := (ae_restrict_iff' measurableSet_Icc).mpr hd
  have he : 0 ≤ᵐ[volume.restrict (Icc s t)] fun u => -deriv f u := by
    filter_upwards [h] with u hu
    exact neg_nonneg.mpr hu
  have hI := intervalIntegral.integral_nonneg_of_ae_restrict ht he
  rw [intervalIntegral.integral_neg, hf.integral_deriv_eq_sub] at hI
  linarith

theorem ac_filippov_continuous_dependence (a b c k η s : ℝ) (x m B y n C : ℝ→ℝ)
    (ha : 0≤a) (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hsol' : interiorACFilippovAfter a b c k η s y n C) :
    ∀ t≥s,(y t-x t)^2+(n t-m t)^2 ≤
      Real.exp (filippovStabilityConstant c k η*(t-s))*((y s-x s)^2+(n s-m s)^2) := by
  obtain ⟨hstate,hac⟩:=hsol
  obtain ⟨hstate',hac'⟩:=hsol'
  intro T hT
  obtain ⟨hcx,hcm,hd⟩:=hac T hT
  obtain ⟨hcy,hcn,hd'⟩:=hac' T hT
  let V:=fun t=>(y t-x t)^2+(n t-m t)^2
  let D:=fun t=>2*(y t-x t)*(X (y t)*fullF a c (n t)-X (x t)*fullF a c (m t))+
    2*(n t-m t)*(η*M (n t)*C t-η*M (m t)*B t)
  let L:=filippovStabilityConstant c k η
  let W:=fun t=>Real.exp (-L*t)*V t
  let Wd:=fun t=>Real.exp (-L*t)*(D t-L*V t)
  have hV : AbsolutelyContinuousOnInterval V s T := by
    have h1:=hcy.fun_sub hcx
    have h2:=hcn.fun_sub hcm
    simpa only [V,pow_two] using (h1.fun_mul h1).fun_add (h2.fun_mul h2)
  have hE : AbsolutelyContinuousOnInterval (fun t:ℝ=>Real.exp (-L*t)) s T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    apply ContDiff.contDiffOn
    fun_prop
  have hW : AbsolutelyContinuousOnInterval W s T := hE.fun_mul hV
  have hv : ∀ᵐ t ∂volume,t∈Icc s T → deriv W t≤0 := by
    filter_upwards [hd,hd'] with t ht ht'
    intro htS
    obtain ⟨hxd,hmd,hB⟩:=ht htS
    obtain ⟨hyd,hnd,hC⟩:=ht' htS
    have hVd : HasDerivAt V (D t) t := by
      have hh := ((hyd.sub hxd).pow 2).add ((hnd.sub hmd).pow 2)
      convert hh using 1
      simp only [Pi.sub_apply,D]
      ring
    have hWd : HasDerivAt W (Wd t) t := by
      have he := ((hasDerivAt_id t).const_mul (-L)).exp
      have hh := he.mul hVd
      convert hh using 1
      · rfl
      · simp only [Wd,id,V]
        ring
    rw [hWd.deriv]
    have hst := hstate t htS.1
    have hst' := hstate' t htS.1
    have hx : 0≤x t ∧ x t≤1 := ⟨hst.1.1.le,hst.1.2.le⟩
    have hy : 0≤y t ∧ y t≤1 := ⟨hst'.1.1.le,hst'.1.2.le⟩
    have hm : 0≤m t ∧ m t≤1 := ⟨hst.2.1.le,hst.2.2.le⟩
    have hn : 0≤n t ∧ n t≤1 := ⟨hst'.2.1.le,hst'.2.2.le⟩
    have h1 := full_x_velocity_onesided a c (x t) (y t) (m t) (n t) ha hx hy hm hn
    have h2 := normal_velocity_onesided a b k (x t) (y t) (m t) (n t) (B t) (C t) hab hb hx hy hm hn hB hC
    have h3 := mul_le_mul_of_nonneg_left h2 hη.le
    have hD : D t≤L*V t := by
      unfold D L V filippovStabilityConstant
      linarith only [h1,h3]
    unfold Wd
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hD)
  have hw : W T≤W s := ac_nonincreasing_endpoint W s T hT hW hv
  have hp := mul_le_mul_of_nonneg_left hw (Real.exp_pos (L*T)).le
  have hleft : Real.exp (L*T)*W T=V T := by
    unfold W
    rw [←mul_assoc,←Real.exp_add]
    simp
  have hright : Real.exp (L*T)*W s=Real.exp (L*(T-s))*V s := by
    unfold W
    rw [←mul_assoc,←Real.exp_add]
    congr 2
    ring
  rw [hleft,hright] at hp
  exact hp

theorem ac_filippov_global_uniqueness (a b c k η s : ℝ) (x m B y n C : ℝ→ℝ)
    (ha : 0≤a) (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hsol' : interiorACFilippovAfter a b c k η s y n C)
    (hx : x s=y s) (hm : m s=n s) :
    ∀ t≥s,x t=y t ∧ m t=n t := by
  intro t ht
  have h := ac_filippov_continuous_dependence a b c k η s x m B y n C ha hab hb hη hsol hsol' t ht
  rw [hx,hm] at h
  simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero,mul_zero] at h
  constructor <;> nlinarith [sq_nonneg (y t-x t),sq_nonneg (n t-m t)]

end
end ViramelisIV
#print axioms ViramelisIV.ac_nonincreasing_endpoint
#print axioms ViramelisIV.ac_filippov_continuous_dependence
#print axioms ViramelisIV.ac_filippov_global_uniqueness
