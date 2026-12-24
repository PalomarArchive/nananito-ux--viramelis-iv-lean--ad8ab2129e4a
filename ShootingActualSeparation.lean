module
public import SaddleActualRhs
public import SaddleMovingSection

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_actual_separation_derivative
    (Z : ℝ→ℝ×ℝ) (Y : ℝ→ℝ→ℝ)
    (a b H c k η κ χ ε ρ L v dx dm : ℝ)
    (hb : 0<b ∧ b<1) (hab : 2*b=1+a) (hk1 : k<1)
    (hn : shootingN a k<b) (hε : 0<ε) (hρ : 0<ρ) (hL : 0≤L)
    (hx : 0<(Z 0).1 ∧ (Z 0).1<1) (hu : 1-(Z 0).1<ε)
    (hm : 0<(Z 0).2 ∧ (Z 0).2<b)
    (hg : 0<shootingG b H c η (Z 0).2)
    (hmatch : (shootingN a k-(Z 0).2)/(1-(Z 0).1)=Y 0 (Real.log ((1-(Z 0).1)/ε)))
    (hY : ∀ p,|p|<ρ → ∀ t<0,HasDerivAt (Y p)
      (saddleFamilyField a b H c k η κ χ (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p,|p|<ρ → ∀ t<0,|Y p t-Y 0 t|≤L*|p|)
    (hCD : ContinuousAt (saddleFamilyField a b H c k η κ χ) (0,1-(Z 0).1,Y 0 (Real.log ((1-(Z 0).1)/ε))))
    (hV : HasDerivAt (fun p=>Y p (Real.log ((1-(Z 0).1)/ε))) v 0)
    (hZ : HasDerivAt Z (dx,dm) 0) :
    let J:=fun p=>shootingN a (k+κ*p)-(1-(Z p).1)*Y p (Real.log ((1-(Z p).1)/ε))-(Z p).2
    J 0=0 ∧ HasDerivAt J
      (a*κ/(2*(1-k)^2)-(1-(Z 0).1)*v+
       dx*(shootingF b k (Z 0).2-(Z 0).1)/(X (Z 0).1*shootingG b H c η (Z 0).2)-dm) 0 := by
  dsimp only
  let u:=fun p=>1-(Z p).1
  let σ:=fun p=>Real.log (u p/ε)
  let y:=Y 0 (σ 0)
  have hu0 : 0<u 0 := sub_pos.mpr hx.2
  have hu1 : u 0<1 := by unfold u; linarith [hx.1]
  have hme : shootingN a k-u 0*y=(Z 0).2 := by
    change (shootingN a k-(Z 0).2)/u 0=y at hmatch
    have hh := (div_eq_iff hu0.ne').mp hmatch
    linarith
  constructor
  · simp only [mul_zero,add_zero]
    change shootingN a k-u 0*y-(Z 0).2=0
    rw [hme,sub_self]
  · have hdx : HasDerivAt (fun p=>(Z p).1) dx 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hZ
    have hdm : HasDerivAt (fun p=>(Z p).2) dm 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hZ
    have hn' := shooting_N_directional_derivative a k κ hk1
    have hmove := saddle_local_moving_section_derivative (saddleFamilyField a b H c k η κ χ) Y u
      (fun p=>shootingN a (k+κ*p)) ε ρ L v (-dx) (a*κ/(2*(1-k)^2))
      hε hρ hL ⟨hu0,hu⟩ (hdx.const_sub 1) hn' hY hLip hCD hV
    have he := saddle_family_physical_rhs a b H c k η κ χ 0 (u 0) y
      ⟨hu0,hu1⟩ hb.1 hab (by simpa using hk1) (by simpa using hn)
      (by simp only [mul_zero,add_zero]; rw [hme]; exact hm.2)
      (by simp only [mul_zero,add_zero]; rw [hme]; exact hg.ne')
    simp only [mul_zero,add_zero,hme,show 1-u 0=(Z 0).1 by unfold u; ring] at he
    have hD := hmove.sub hdm
    change HasDerivAt _ (a*κ/(2*(1-k)^2)-(-dx)*(y+saddleFamilyField a b H c k η κ χ (0,u 0,y))-u 0*v-dm) 0 at hD
    rw [he] at hD
    convert hD using 1
    unfold u
    ring

end
end ViramelisIV
#print axioms ViramelisIV.shooting_actual_separation_derivative
