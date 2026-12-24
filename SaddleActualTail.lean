module
public import SaddleActualRhs
public import ShootingRatioRegular

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem saddle_actual_tail_determinant (x m E : ℝ→ℝ) (Y : ℝ→ℝ→ℝ) (V : ℝ→ℝ)
    (a b H c k η κ χ ε t : ℝ)
    (hb : 0<b ∧ b<1) (hab : 2*b=1+a) (hk : k<1)
    (hn : shootingN a k<b) (hη : 0<η) (hε : 0<ε)
    (hx : 0<x t ∧ x t<1) (hu : 1-x t<ε)
    (hm : 0<m t ∧ m t<b) (hg : 0<shootingG b H c η (m t))
    (hmatch : (shootingN a k-m t)/(1-x t)=Y 0 (Real.log ((1-x t)/ε)))
    (hCD : ContDiffAt ℝ 1 (saddleFamilyField a b H c k η κ χ)
      (0,1-x t,Y 0 (Real.log ((1-x t)/ε))))
    (hVp : ∀ q<0,HasDerivAt (fun p=>Y p q) (V q) 0)
    (hVd : ∀ q<0,HasDerivAt V
      (partialY (saddleFamilyField a b H c k η κ χ) 0 (ε*Real.exp q) (Y 0 q)*V q+
       partialP (saddleFamilyField a b H c k η κ χ) 0 (ε*Real.exp q) (Y 0 q)) q)
    (hxd : HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : HasDerivAt m (shootingW b k x m t) t)
    (hEd : HasDerivAt E (-E t*shootingSlope b k (m t)) t) :
    HasDerivAt (fun s=>-E s*shootingG b H c η (m s)*
      (a*κ/(2*(1-k)^2)-(1-x s)*V (Real.log ((1-x s)/ε))))
      (E t*(-χ*(shootingF b k (m t)-x t)/(η*M (m t)*(b-m t))+
       κ*shootingG b H c η (m t)*shootingH b (m t))) t := by
  let u:=fun s=>1-x s
  let σ:=fun s=>Real.log (u s/ε)
  let g:=fun s=>shootingG b H c η (m s)
  let w:=shootingW b k x m t
  let n':=a*κ/(2*(1-k)^2)
  let P:=-χ/(η*M (m t)*(b-m t))
  let Q:=-κ*shootingH b (m t)
  have hu0 : 0<u t := sub_pos.mpr hx.2
  have hu1 : u t<1 := by unfold u; linarith [hx.1]
  have hσ : σ t<0 := Real.log_neg (div_pos hu0 hε) ((div_lt_iff₀ hε).mpr (by simpa using hu))
  have he : ε*Real.exp (σ t)=u t := by
    unfold σ
    rw [Real.exp_log (div_pos hu0 hε),mul_div_cancel₀ _ hε.ne']
  have hme : shootingN a k-u t*Y 0 (σ t)=m t := by
    change (shootingN a k-m t)/u t=Y 0 (σ t) at hmatch
    have hh := (div_eq_iff hu0.ne').mp hmatch
    linarith
  have hV := hVd (σ t) hσ
  rw [he] at hV
  have heq := saddle_actual_parameter_rhs_formula (fun p=>Y p (σ t)) a b H c k η κ χ (u t) (V (σ t))
    ⟨hu0,hu1⟩ hb hab hk hn hη (by rw [hme]; exact hm) (by rw [hme]; exact hg.ne') hCD (hVp _ hσ)
  dsimp only at heq
  rw [hme,show 1-u t=x t by unfold u; ring] at heq
  rw [heq] at hV
  have hUd : HasDerivAt u (-u t*(1-u t)*g t) t := by
    convert hxd.const_sub 1 using 1
    unfold u g X
    ring
  have hσd : HasDerivAt σ (-(1-u t)*g t) t := by
    convert shooting_log_height_derivative x t ε (g t) hε hx hxd using 1
    unfold u
    ring
  have hv := saddle_tail_variation_derivative u σ V t n' w (g t) (shootingSlope b k (m t))
    (shootingGD b H c η (m t)) P Q hu0.ne' hg.ne' (by unfold u; linarith [hx.1]) hUd hσd
    (by simpa only [u,g,w,shootingW,n',P,Q,sub_sub_cancel] using hV)
  have hGd : HasDerivAt g (shootingGD b H c η (m t)*w) t :=
    (shootingG_derivative_height b H c η (m t) hb hm hη).comp t hmd
  have hh := saddle_tail_determinant_derivative E g (fun s=>n'-u s*V (σ s)) t w
    (shootingSlope b k (m t)) (shootingGD b H c η (m t)) P Q hg.ne' hEd hGd hv
  convert hh using 1
  unfold w shootingW g P Q
  ring

end
end ViramelisIV
#print axioms ViramelisIV.saddle_actual_tail_determinant
