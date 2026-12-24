module
public import SaddleConnectionTailRich
public import ShootingSensitivity
public import ShootingActualSeparation
public import ShootingBaseMatch
public import ShootingFamilyContinuous
public import NormalizedVariation
public import VariationalJumpContinuous

@[expose] public section


open Set Filter MeasureTheory Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_connection_separation_sensitivity_rich
    (x m E : ℝ→ℝ) (a b l H c k η κ χ Ik Ic : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<shootingN a k ∧ shootingN a k<b)
    (hab : 2*b=1+a) (hk : k<shootingK0 b) (hk1 : k<1)
    (hη : 0<η) (hf : activeF b H c l=0)
    (hcx : Continuous x) (hcm : Continuous m)
    (hstart : x 0=shootingF b k a ∧ m 0=a)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a (shootingN a k))
    (hxd : ∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (shootingW b k x m t) t)
    (hw : ∀ t>0,0<shootingW b k x m t)
    (hxlim : Tendsto x atTop (𝓝 1)) (hmlim : Tendsto m atTop (𝓝 (shootingN a k)))
    (hEpos : ∀ t,0<E t)
    (hEd : ∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t)
    (hElim : Tendsto E atTop (𝓝 0))
    (hIf : ∀ t≥0,IntervalIntegrable (fun u=>E u*shootingH b (m u)*shootingG b H c η (m u)) volume 0 t)
    (hIg : ∀ t≥0,IntervalIntegrable (fun u=>E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) volume 0 t)
    (hIk : Tendsto (fun t=>∫ u in 0..t,E u*shootingH b (m u)*shootingG b H c η (m u)) atTop (𝓝 Ik))
    (hIc : Tendsto (fun t=>∫ u in 0..t,E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) atTop (𝓝 Ic)) :
    ∃ (S A N ε ρ r C : ℝ) (Z : ℝ→ℝ→ℝ×ℝ) (Y : ℝ→ℝ→ℝ),
      0<S ∧ 0<A ∧ A<a ∧ shootingN a k<N ∧ N<b ∧ 0<ε ∧ ε<1 ∧ 0<ρ ∧ 0≤C ∧ 0<r ∧ r<1/(shootingSlope b k (shootingN a k)+shootingG b H c η (shootingN a k)) ∧
      (∀ p∈Icc (-ρ) ρ,∀ t≤0,Y p t∈Icc (1/(shootingSlope b k (shootingN a k)+shootingG b H c η (shootingN a k))-r) (1/(shootingSlope b k (shootingN a k)+shootingG b H c η (shootingN a k))+r)) ∧
      (∀ p,|p|<ρ → ∀ t<0,HasDerivAt (Y p) (saddleFamilyField a b H c k η κ χ (p,ε*Real.exp t,Y p t)) t) ∧
      (∀ p t,t∈Icc 0 S → dist (Z p t) (Z 0 t)≤C*|p|) ∧
      1-x S<ε ∧ 1-x S<(shootingN a k-l)/(4*(1/(shootingSlope b k (shootingN a k)+shootingG b H c η (shootingN a k))+r)) ∧
      (∀ p,Z p 0=(shootingF b (k+κ*p) a,a) ∧
        ∀ t,HasDerivAt (Z p) (paramShooting b H c k η κ χ (p,clampRect A N (Z p t))) t) ∧
      (∀ t∈Icc 0 S,Z 0 t=(x t,m t)) ∧ 0<shootingG b H c η (m S) ∧
      let J:=fun p=>shootingN a (k+κ*p)-(1-(Z p S).1)*Y p (Real.log ((1-(Z p S).1)/ε))-(Z p S).2
      J 0=0 ∧ HasDerivAt J ((κ*Ik-χ*Ic)/(E S*shootingG b H c η (m S))) 0 := by
  obtain ⟨S,ρ,ε,L,r,Y,V,hS,hρ,hε,hε1,hL,hr,hr0,hYb,hY,hLip,hVp,hmatch,hRight,hRlim⟩ :=
    saddle_connection_tail_family_rich x m E a b l H c k η κ χ hb ha hl hab hk hk1 hη hf hcx hcm hstate hxd hmd hw hxlim hmlim hEd hElim
  let A:=a/2
  let N:=(shootingN a k+b)/2
  let T:=S+1
  have hA : 0<A := by unfold A; linarith [ha.1]
  have hAa : A<a := by unfold A; linarith [ha.1]
  have han : a<shootingN a k := lt_trans ha.2 hl.1
  have hNn : shootingN a k<N := by unfold N; linarith [hl.2]
  have hNb : N<b := by unfold N; linarith [hl.2]
  have hAN : A≤N := le_of_lt (lt_trans (lt_trans hAa han) hNn)
  have hT : 0<T := by unfold T; linarith
  obtain ⟨Z,hZ⟩ := joint_clipped_shooting_family_exists a b H c k η κ χ A N hb hη hA hAN hNb
  have hstate' : ∀ t∈Icc 0 T,(x t,m t)∈Icc (0:ℝ) 1 ×ˢ Icc A N := by
    intro t ht
    have hh := hstate t ht.1
    exact ⟨⟨hh.1.1.le,hh.1.2.le⟩,⟨le_trans hAa.le hh.2.1,le_trans hh.2.2 hNn.le⟩⟩
  have hbase := clipped_shooting_family_base_matches Z x m a b H c k η κ χ A N T hb hη hA hAN hNb hT.le hZ hstart hstate'
    (fun t ht=>hxd t ht.1) (fun t ht=>hmd t ht.1)
  have hbase' : ∀ t∈Icc 0 T,Z 0 t∈Ioo (0:ℝ) 1 ×ˢ Ioo A N := by
    intro t ht
    rw [hbase t ht]
    have hh := hstate t ht.1
    exact ⟨hh.1,⟨lt_of_lt_of_le hAa hh.2.1,lt_of_le_of_lt hh.2.2 hNn⟩⟩
  obtain ⟨C,hC,hdep⟩ := joint_clipped_shooting_family_bound Z a b H c k η κ χ A N T hb hη hA hAN hNb ha.1
    (lt_trans han hl.2) hT.le hZ
  obtain ⟨W,hW0,hWc,hWp,hWd⟩ := finite_shooting_family_variation_continuous Z a b H c k η κ χ A N T C
    hb hη hA hAN hNb hT hC hZ hdep hbase'
  have hST : S<T := by unfold T; linarith
  have hSsub : Icc (0:ℝ) S ⊆ Icc 0 T := Icc_subset_Icc_right hST.le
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
    have hWc' := hWc.mono hSsub
    exact hEc.mul (((hFc.sub hcx.continuousOn).mul (hWc'.fst.div hXc (fun t ht=>hX0 t ht.1))).sub
      (hGc.mul hWc'.snd))
  have hDd : ∀ t∈Ioo 0 S,HasDerivAt Dleft (κ*f t-χ*g t) t := by
    intro t ht
    have hh := hWd t ⟨ht.1,lt_trans ht.2 hST⟩
    rw [hbase t (hSsub (Ioo_subset_Icc_self ht))] at hh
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
  have hZS := hbase S (hSsub hS0)
  obtain ⟨huS,huTiny,hgS,hmS,hcdS⟩ := hmatch S le_rfl
  have hlog : Real.log ((1-x S)/ε)<0 := Real.log_neg (div_pos (sub_pos.mpr (hstate S hS.le).1.2) hε) ((div_lt_iff₀ hε).mpr (by simpa using huS))
  have hh := shooting_actual_separation_derivative (fun p=>Z p S) Y a b H c k η κ χ ε ρ L
    (V (Real.log ((1-x S)/ε))) (W S).1 (W S).2 hb hab hk1 hl.2 hε hρ hL
    (by rw [hZS]; exact (hstate S hS.le).1) (by rwa [hZS])
    (by rw [hZS]; exact hM S hS.le) (by rwa [hZS])
    (by rwa [hZS]) hY hLip (by rw [hZS]; exact hcdS.continuousAt)
    (by rw [hZS]; exact hVp _ hlog) (hWp S (hSsub hS0))
  refine ⟨S,A,N,ε,ρ,r,C,Z,Y,hS,hA,hAa,hNn,hNb,hε,hε1,hρ,hC,hr,hr0,hYb,hY,fun p t ht=>hdep p t (hSsub ht),huS,huTiny,hZ,fun t ht=>hbase t (hSsub ht),hgS,hh.1,?_⟩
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
#print axioms ViramelisIV.shooting_connection_separation_sensitivity_rich
