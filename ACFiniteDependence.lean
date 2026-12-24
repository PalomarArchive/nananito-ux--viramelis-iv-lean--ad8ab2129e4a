module
public import ACFilippovDependence

@[expose] public section


open Set Filter MeasureTheory
namespace ViramelisIV
noncomputable section

theorem ac_filippov_finite_dependence (a b c k η s T : ℝ) (x m B y n C : ℝ→ℝ)
    (ha : 0≤a) (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η)
    (hT : s≤T)
    (hstate : ∀ t∈Icc s T,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hstate' : ∀ t∈Icc s T,(0<y t ∧ y t<1) ∧ (0<n t ∧ n t<1))
    (hcx : AbsolutelyContinuousOnInterval x s T) (hcm : AbsolutelyContinuousOnInterval m s T)
    (hcy : AbsolutelyContinuousOnInterval y s T) (hcn : AbsolutelyContinuousOnInterval n s T)
    (hd : ∀ᵐ t ∂volume,t∈Icc s T → HasDerivAt x (X (x t)*fullF a c (m t)) t ∧ HasDerivAt m (η*M (m t)*B t) t ∧ fullFilippovNormal a b k (x t) (m t) (B t))
    (hd' : ∀ᵐ t ∂volume,t∈Icc s T → HasDerivAt y (X (y t)*fullF a c (n t)) t ∧ HasDerivAt n (η*M (n t)*C t) t ∧ fullFilippovNormal a b k (y t) (n t) (C t)) :
    (y T-x T)^2+(n T-m T)^2 ≤
      Real.exp (filippovStabilityConstant c k η*(T-s))*((y s-x s)^2+(n s-m s)^2) := by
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
    have hst := hstate t htS
    have hst' := hstate' t htS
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


end
end ViramelisIV
#print axioms ViramelisIV.ac_filippov_finite_dependence
