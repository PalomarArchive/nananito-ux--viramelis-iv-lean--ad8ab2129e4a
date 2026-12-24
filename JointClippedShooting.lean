module
public import ParamShooting

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem joint_clipped_shooting_family_exists (a b H c k η κ χ A N : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hA : 0<A) (hAN : A≤N) (hNb : N<b) :
    ∃ Z : ℝ→ℝ→ℝ×ℝ,∀ p, Z p 0=(shootingF b (k+κ*p) a,a) ∧
        ∀ t,HasDerivAt (Z p) (paramShooting b H c k η κ χ (p,clampRect A N (Z p t))) t := by
  have hex (p : ℝ) : ∃ z : ℝ→ℝ×ℝ,z 0=(shootingF b (k+κ*p) a,a) ∧
        ∀ t,HasDerivAt z (paramShooting b H c k η κ χ (p,clampRect A N (z t))) t := by
    obtain ⟨K,L,hLip,hBound⟩ := clampRect_extension (shootingVector b H (c+χ*p) (k+κ*p) η) A N hAN
      (shootingVector_contDiffOn b H (c+χ*p) (k+κ*p) η A N hb hA hNb hη)
    exact bounded_lipschitz_ode_global _ (shootingF b (k+κ*p) a,a) K L hLip hBound
  choose Z hZ using hex
  exact ⟨Z,hZ⟩

theorem joint_clipped_shooting_family_bound (Z : ℝ→ℝ→ℝ×ℝ) (a b H c k η κ χ A N T : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hA : 0<A) (hAN : A≤N) (hNb : N<b)
    (ha : 0<a) (hab : a<b) (hT : 0≤T)
    (hZ : ∀ p, Z p 0=(shootingF b (k+κ*p) a,a) ∧
        ∀ t,HasDerivAt (Z p) (paramShooting b H c k η κ χ (p,clampRect A N (Z p t))) t) :
    ∃ L≥0,∀ p,∀ t∈Icc 0 T,dist (Z p t) (Z 0 t)≤L*|p| := by
  obtain ⟨K,_,hLip,_⟩ := clampRect_extension (shootingVector b H c k η) A N hAN
    (shootingVector_contDiffOn b H c k η A N hb hA hNb hη)
  let d:=a/(b-a)*|κ|
  let e:= |κ| *(N/(b-N))+|χ| /(η*A*(1-N)*(b-N))
  have hd : 0≤d := by unfold d; positivity
  have he : 0≤e := by
    have hN0 : 0<N := lt_of_lt_of_le hA hAN
    have hN1 : N<1 := lt_trans hNb hb.2
    unfold e
    exact add_nonneg (mul_nonneg (abs_nonneg _) (div_nonneg hN0.le (sub_nonneg.mpr hNb.le)))
      (div_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hη.le hA.le) (sub_nonneg.mpr hN1.le)) (sub_nonneg.mpr hNb.le)))
  have hb' : ∀ p t,dist (paramShooting b H c k η κ χ (p,clampRect A N (Z p t)))
      ((shootingVector b H c k η ∘ clampRect A N) (Z p t))≤e*|p| := by
    intro p t
    have hh := param_shooting_difference b H c k η κ χ A N p 0 (Z p t) hb hη hA hAN hNb
    simpa [paramShooting,Function.comp_apply,e] using hh
  have hinit (p : ℝ) : dist (Z p 0) (Z 0 0)≤d*|p| := by
    rw [(hZ p).1,(hZ 0).1,shooting_parameter_initial_difference a b (k+κ*p) (k+κ*0) ha hab]
    rw [show k+κ*p-(k+κ*0)=κ*p by ring,abs_mul]
    unfold d
    ring_nf
    rfl
  have hbase (t : ℝ) : HasDerivAt (Z 0) ((shootingVector b H c k η ∘ clampRect A N) (Z 0 t)) t := by
    simpa [paramShooting,Function.comp_apply] using (hZ 0).2 t
  have hest (p t : ℝ) (ht : t∈Icc 0 T) : dist (Z p t) (Z 0 t)≤gronwallBound (d*|p|) K (e*|p|) t := by
    have hh := dist_le_of_approx_trajectories_ODE
      (v:=fun _ z=>(shootingVector b H c k η ∘ clampRect A N) z)
      (f:=Z p) (g:=Z 0) (f':=fun t=>paramShooting b H c k η κ χ (p,clampRect A N (Z p t)))
      (g':=fun t=>(shootingVector b H c k η ∘ clampRect A N) (Z 0 t))
      (a:=0) (b:=T) (K:=K) (εf:=e*|p|) (εg:=0) (δ:=d*|p|)
      (fun _=>hLip)
      (fun u hu=>((hZ p).2 u).continuousAt.continuousWithinAt)
      (fun u hu=>((hZ p).2 u).hasDerivWithinAt)
      (fun u hu=>hb' p u)
      (fun u hu=>(hbase u).continuousAt.continuousWithinAt)
      (fun u hu=>(hbase u).hasDerivWithinAt)
      (fun u hu=>by simp) (hinit p) t ht
    simpa only [add_zero,sub_zero] using hh
  let L:=gronwallBound d K e T
  have hL : 0≤L := by
    have hh := gronwallBound_mono (δ:=d) (ε:=e) hd he K.coe_nonneg hT
    rw [gronwallBound_x0] at hh
    exact le_trans hd hh
  refine ⟨L,hL,?_⟩
  intro p t ht
  have hmono := gronwallBound_mono (mul_nonneg hd (abs_nonneg p)) (mul_nonneg he (abs_nonneg p)) K.coe_nonneg ht.2
  have hEq : gronwallBound (d*|p|) (K:ℝ) (e*|p|) T=L*|p| := by
    unfold L gronwallBound
    split_ifs with h
    · ring
    · field_simp [h]
  exact le_trans (hest p t ht) (hEq ▸ hmono)

end
end ViramelisIV
#print axioms ViramelisIV.joint_clipped_shooting_family_exists
#print axioms ViramelisIV.joint_clipped_shooting_family_bound
