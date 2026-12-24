module
public import JointCriticalSeparationTiny
public import ShootingFixedFamilySensitivity

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem shooting_given_variations_separation_derivative
    (Z : ℝ→ℝ→ℝ×ℝ) (Y : ℝ→ℝ→ℝ) (V : ℝ→ℝ) (W : ℝ→ℝ×ℝ) (x m E : ℝ→ℝ)
    (a b l H c k η κ χ Ik Ic S ε ρ L : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<shootingN a k ∧ shootingN a k<b)
    (hab : 2*b=1+a) (hk1 : k<1) (hη : 0<η) (hS : 0<S) (hε : 0<ε) (hρ : 0<ρ) (hL : 0≤L)
    (hcx : Continuous x) (hcm : Continuous m)
    (hstart : x 0=shootingF b k a ∧ m 0=a)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a (shootingN a k))
    (hxd : ∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (shootingW b k x m t) t)
    (hEpos : ∀ t,0<E t)
    (hEd : ∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t)
    (hElim : Tendsto E atTop (𝓝 0))
    (hxlim : Tendsto x atTop (𝓝 1)) (hmlim : Tendsto m atTop (𝓝 (shootingN a k)))
    (_hw : ∀ t>0,0<shootingW b k x m t)
    (hIf : ∀ t≥0,IntervalIntegrable (fun u=>E u*shootingH b (m u)*shootingG b H c η (m u)) volume 0 t)
    (hIg : ∀ t≥0,IntervalIntegrable (fun u=>E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) volume 0 t)
    (hIk : Tendsto (fun t=>∫ u in 0..t,E u*shootingH b (m u)*shootingG b H c η (m u)) atTop (𝓝 Ik))
    (hIc : Tendsto (fun t=>∫ u in 0..t,E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) atTop (𝓝 Ic))
    (hY : ∀ p,|p|<ρ → ∀ t<0,HasDerivAt (Y p) (saddleFamilyField a b H c k η κ χ (p,ε*Real.exp t,Y p t)) t)
    (hLip : ∀ p,|p|<ρ → ∀ t<0,|Y p t-Y 0 t|≤L*|p|)
    (hVp : ∀ t<0,HasDerivAt (fun p=>Y p t) (V t) 0)
    (hVd : ∀ t<0,HasDerivAt V
      (partialY (saddleFamilyField a b H c k η κ χ) 0 (ε*Real.exp t) (Y 0 t)*V t+
       partialP (saddleFamilyField a b H c k η κ χ) 0 (ε*Real.exp t) (Y 0 t)) t)
    (hVB : ∃ B≥0,∀ t<0,|V t|≤B)
    (hmatch : ∀ t≥S,1-x t<ε ∧ 0<shootingG b H c η (m t) ∧
        (shootingN a k-m t)/(1-x t)=Y 0 (Real.log ((1-x t)/ε)) ∧
        ContDiffAt ℝ 1 (saddleFamilyField a b H c k η κ χ) (0,1-x t,Y 0 (Real.log ((1-x t)/ε))))
    (hbase : ∀ t∈Icc 0 S,Z 0 t=(x t,m t))
    (hW0 : W 0=(-κ*shootingH b a,0))
    (hWc : ContinuousOn W (Icc 0 S))
    (hWp : ∀ t∈Icc 0 S,HasDerivAt (fun p=>Z p t) (W t) 0)
    (hWd : ∀ t∈Ioo 0 S,HasDerivAt W ((fderiv ℝ (paramShooting b H c k η κ χ) (0,(x t,m t))) (1,W t)) t) :
    let J:=fun p=>shootingN a (k+κ*p)-(1-(Z p S).1)*Y p (Real.log ((1-(Z p S).1)/ε))-(Z p S).2
    J 0=0 ∧ HasDerivAt J ((κ*Ik-χ*Ic)/(E S*shootingG b H c η (m S))) 0 := by
  dsimp only
  have hn : 0<shootingN a k ∧ shootingN a k<b := ⟨by linarith [ha.1,ha.2,hl.1],hl.2⟩
  have hM0 (t : ℝ) (ht : 0≤t) : 0<m t ∧ m t<b := ⟨lt_of_lt_of_le ha.1 (hstate t ht).2.1,lt_of_le_of_lt (hstate t ht).2.2 hl.2⟩
  have hRight : ∀ t≥S,HasDerivAt (fun s=>-E s*shootingG b H c η (m s)*
        (a*κ/(2*(1-k)^2)-(1-x s)*V (Real.log ((1-x s)/ε))))
        (E t*(-χ*(shootingF b k (m t)-x t)/(η*M (m t)*(b-m t))+
       κ*shootingG b H c η (m t)*shootingH b (m t))) t := by
    intro t ht
    have ht0:=le_trans hS.le ht
    exact saddle_actual_tail_determinant x m E Y V a b H c k η κ χ ε t hb hab hk1 hn.2 hη hε
      (hstate t ht0).1 (hmatch t ht).1 (hM0 t ht0) (hmatch t ht).2.1
      (hmatch t ht).2.2.1 (hmatch t ht).2.2.2 hVp hVd (hxd t ht0) (hmd t ht0) (hEd t ht0)
  have hRlim : Tendsto (fun s=>-E s*shootingG b H c η (m s)*
        (a*κ/(2*(1-k)^2)-(1-x s)*V (Real.log ((1-x s)/ε)))) atTop (𝓝 0) := by
    obtain ⟨B,hB,hVB⟩:=hVB
    have huL : Tendsto (fun t=>1-x t) atTop (𝓝 0) := by simpa only [sub_self] using hxlim.const_sub 1
    have hgL : Tendsto (fun t=>shootingG b H c η (m t)) atTop (𝓝 (shootingG b H c η (shootingN a k))) :=
      (shootingG_height_differentiable b H c η (shootingN a k) hb hn hη).continuousAt.tendsto.comp hmlim
    exact saddle_tail_limit (fun t=>1-x t) V (fun t=>Real.log ((1-x t)/ε)) E
      (fun t=>shootingG b H c η (m t)) (a*κ/(2*(1-k)^2)) B (shootingG b H c η (shootingN a k)) S
      hB huL hElim hgL (fun t ht=>hVB _ (Real.log_neg (div_pos (sub_pos.mpr (hstate t (hS.le.trans ht)).1.2) hε) ((div_lt_iff₀ hε).mpr (by simpa using (hmatch t ht).1))))
  let f:=fun u=>E u*shootingH b (m u)*shootingG b H c η (m u)
  let g:=fun u=>E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))
  let Dleft:=fun t=>E t*((shootingF b k (m t)-x t)*((W t).1/X (x t))-shootingG b H c η (m t)*(W t).2)
  let Dright:=fun t=>-E t*shootingG b H c η (m t)*
    (a*κ/(2*(1-k)^2)-(1-x t)*V (Real.log ((1-x t)/ε)))
  have hD0 : Dleft 0=0 := by unfold Dleft; rw [hW0,hstart.1,hstart.2]; simp
  have hM (t : ℝ) (ht : 0≤t) : 0<m t ∧ m t<b :=
    ⟨lt_of_lt_of_le ha.1 (hstate t ht).2.1,lt_of_le_of_lt (hstate t ht).2.2 hl.2⟩
  have hX0 (t : ℝ) (ht : 0≤t) : X (x t)≠0 := by
    unfold X
    exact (mul_pos (hstate t ht).1.1 (sub_pos.mpr (hstate t ht).1.2)).ne'
  have hDc : ContinuousOn Dleft (Icc 0 S) := by
    have hEc : ContinuousOn E (Icc 0 S) := fun t ht=>(hEd t ht.1).continuousAt.continuousWithinAt
    have hFc : ContinuousOn (fun t=>shootingF b k (m t)) (Icc 0 S) := fun t ht=>
      ((shootingF_derivative b k (m t) (hM t ht.1).2.ne).continuousAt.comp hcm.continuousAt).continuousWithinAt
    have hGc : ContinuousOn (fun t=>shootingG b H c η (m t)) (Icc 0 S) := fun t ht=>
      ((shootingG_height_differentiable b H c η (m t) hb (hM t ht.1) hη).continuousAt.comp hcm.continuousAt).continuousWithinAt
    have hXc : ContinuousOn (fun t=>X (x t)) (Icc 0 S) := by unfold X; fun_prop
    have hWc' := hWc
    exact hEc.mul (((hFc.sub hcx.continuousOn).mul (hWc'.fst.div hXc (fun t ht=>hX0 t ht.1))).sub
      (hGc.mul hWc'.snd))
  have hDd : ∀ t∈Ioo 0 S,HasDerivAt Dleft (κ*f t-χ*g t) t := by
    intro t ht
    have hh := hWd t ht
    have hd := shooting_normalized_determinant x m E W t b H c k η κ χ hb (hM t ht.1.le) hη
      (hstate t ht.1.le).1 (hxd t ht.1.le) (hmd t ht.1.le) (hEd t ht.1.le) hh
    convert hd using 1
    unfold f g
    ring
  have hDr : ∀ t≥S,HasDerivAt Dright (κ*f t-χ*g t) t := by
    intro t ht
    have hd := hRight t ht
    convert hd using 1
    unfold f g
    ring
  have hJump := variational_jump_from_two_integrals_continuous Dleft Dright f g S κ χ Ik Ic hS.le hD0 hIf hIg hDc hDd hDr hRlim hIk hIc
  have hS0 : S∈Icc (0:ℝ) S := ⟨hS.le,le_rfl⟩
  have hZS := hbase S hS0
  obtain ⟨huS,hgS,hmS,hcdS⟩ := hmatch S le_rfl
  have hlog : Real.log ((1-x S)/ε)<0 := Real.log_neg (div_pos (sub_pos.mpr (hstate S hS.le).1.2) hε) ((div_lt_iff₀ hε).mpr (by simpa using huS))
  have hh := shooting_actual_separation_derivative (fun p=>Z p S) Y a b H c k η κ χ ε ρ L
    (V (Real.log ((1-x S)/ε))) (W S).1 (W S).2 hb hab hk1 hl.2 hε hρ hL
    (by rw [hZS]; exact (hstate S hS.le).1) (by rwa [hZS])
    (by rw [hZS]; exact hM S hS.le) (by rwa [hZS])
    (by rwa [hZS]) hY hLip (by rw [hZS]; exact hcdS.continuousAt)
    (by rw [hZS]; exact hVp _ hlog) (hWp S hS0)
  refine ⟨hh.1,?_⟩
  have hd := hh.2
  rw [hZS] at hd
  have haD := shooting_local_separation_determinant (E S) (shootingG b H c η (m S))
    (shootingF b k (m S)-x S) (X (x S)) (W S).1 (W S).2
    (a*κ/(2*(1-k)^2)-(1-x S)*V (Real.log ((1-x S)/ε))) hgS.ne' (hX0 S hS.le)
  change Dleft S-Dright S=_ at haD
  have hEq : a*κ/(2*(1-k)^2)-(1-x S)*V (Real.log ((1-x S)/ε))+
      (W S).1*(shootingF b k (m S)-x S)/(X (x S)*shootingG b H c η (m S))-(W S).2 =
      (κ*Ik-χ*Ic)/(E S*shootingG b H c η (m S)) := by
    apply (eq_div_iff (mul_pos (hEpos S) hgS).ne').mpr
    rw [←hJump,haD]
    ring
  rw [hEq] at hd
  exact hd

end
end ViramelisIV
#print axioms ViramelisIV.shooting_given_variations_separation_derivative
