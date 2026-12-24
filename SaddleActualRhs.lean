module
public import SaddleParameterRhs
public import SaddlePhysicalRhs

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_N_directional_derivative (a k κ : ℝ) (hk : k<1) :
    HasDerivAt (fun p=>shootingN a (k+κ*p)) (a*κ/(2*(1-k)^2)) 0 := by
  let den:=fun p:ℝ=>2*(1-(k+κ*p))
  have hd : HasDerivAt den (-2*κ) 0 := by
    have hh := ((((hasDerivAt_id (0:ℝ)).const_mul κ).const_add k).const_sub 1).const_mul 2
    convert hh using 1
    · rfl
    · ring
  have hh := (hasDerivAt_const (0:ℝ) a).div hd (by unfold den; simp [sub_ne_zero.mpr hk.ne'])
  convert hh using 1
  · rfl
  · simp only [den,mul_zero,add_zero,zero_mul,zero_sub]
    field_simp [sub_ne_zero.mpr hk.ne']

theorem saddle_actual_parameter_rhs_formula (Y : ℝ→ℝ) (a b H c k η κ χ u v : ℝ)
    (hu : 0<u ∧ u<1) (hb : 0<b ∧ b<1) (hab : 2*b=1+a) (hk : k<1)
    (hn : shootingN a k<b) (hη : 0<η)
    (hm : 0<shootingN a k-u*Y 0 ∧ shootingN a k-u*Y 0<b)
    (hg : shootingG b H c η (shootingN a k-u*Y 0)≠0)
    (hCD : ContDiffAt ℝ 1 (saddleFamilyField a b H c k η κ χ) (0,u,Y 0))
    (hY : HasDerivAt Y v 0) :
    let m:=shootingN a k-u*Y 0
    let V:=a*κ/(2*(1-k)^2)-u*v
    let g:=shootingG b H c η m
    let w:=shootingF b k m-(1-u)
    let Fm:=shootingSlope b k m
    let gm:=shootingGD b H c η m
    let P:=-χ/(η*M m*(b-m))
    let Q:=-κ*shootingH b m
    partialY (saddleFamilyField a b H c k η κ χ) 0 u (Y 0)*v+
      partialP (saddleFamilyField a b H c k η κ χ) 0 u (Y 0)=
      (Fm*V+Q)/(u*(1-u)*g)-w*(gm*V+P)/(u*(1-u)*g^2)-v := by
  let n:=fun p=>shootingN a (k+κ*p)
  let m:=fun p=>n p-u*Y p
  let g:=fun p=>shootingG b H (c+χ*p) η (m p)
  have hn0 : n 0=shootingN a k := by simp [n]
  have hm0 : m 0=shootingN a k-u*Y 0 := by simp [m,hn0]
  have hg0 : g 0=shootingG b H c η (shootingN a k-u*Y 0) := by simp [g,hm0]
  have hnd := shooting_N_directional_derivative a k κ hk
  have hmc : ContinuousAt m 0 := hnd.continuousAt.sub (hY.continuousAt.const_mul u)
  have hnc : ContinuousAt n 0 := hnd.continuousAt
  have hgden : η*M (m 0)*(b-m 0)≠0 := by
    rw [hm0]
    unfold M
    exact (mul_pos (mul_pos hη (mul_pos hm.1 (sub_pos.mpr (lt_trans hm.2 hb.2)))) (sub_pos.mpr hm.2)).ne'
  have hgc : ContinuousAt g 0 := by
    have hn' : ContinuousAt (fun p:ℝ=>H-(m p-b)^2/2-(c+χ*p)) 0 := by fun_prop
    have hd' : ContinuousAt (fun p:ℝ=>η*M (m p)*(b-m p)) 0 := by unfold M; fun_prop
    exact hn'.div hd' hgden
  have he1 : ∀ᶠ p : ℝ in 𝓝 0,k+κ*p<1 := by
    have hh : ContinuousAt (fun p:ℝ=>k+κ*p) 0 := by fun_prop
    exact hh.eventually_lt continuousAt_const (by simpa using hk)
  have he2 : ∀ᶠ p : ℝ in 𝓝 0,n p<b := hnc.eventually_lt continuousAt_const (by rwa [hn0])
  have he3 : ∀ᶠ p : ℝ in 𝓝 0,m p<b := hmc.eventually_lt continuousAt_const (by rw [hm0]; exact hm.2)
  have he4 : ∀ᶠ p : ℝ in 𝓝 0,g p≠0 := hgc.eventually_ne (by rwa [hg0])
  have hEq : ∀ᶠ p in 𝓝 (0:ℝ),saddleFamilyField a b H c k η κ χ (p,u,Y p) =
      (shootingF b (k+κ*p) (n p-u*Y p)-(1-u)) /
      (X (1-u)*shootingG b H (c+χ*p) η (n p-u*Y p))-Y p := by
    filter_upwards [he1,he2,he3,he4] with p hp hn' hm' hg'
    exact saddle_family_physical_rhs a b H c k η κ χ p u (Y p) hu hb.1 hab hp hn' hm' hg'
  have hh := saddle_parameter_rhs_formula (saddleFamilyField a b H c k η κ χ) Y n u v
    (a*κ/(2*(1-k)^2)) b H c k η κ χ hu hb hη (by rw [hn0]; exact hm) (by rwa [hn0]) hCD hY hnd hEq
  simpa only [hn0] using hh

end
end ViramelisIV
#print axioms ViramelisIV.shooting_N_directional_derivative
#print axioms ViramelisIV.saddle_actual_parameter_rhs_formula
