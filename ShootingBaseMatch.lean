module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.Gronwall
public import JointClippedShooting

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem clipped_shooting_family_base_matches (Z : ℝ→ℝ→ℝ×ℝ) (x m : ℝ→ℝ)
    (a b H c k η κ χ A N T : ℝ)
    (hb : 0<b ∧ b<1) (hη : 0<η) (hA : 0<A) (hAN : A≤N) (hNb : N<b)
    (_hT : 0≤T)
    (hZ : ∀ p, Z p 0=(shootingF b (k+κ*p) a,a) ∧
        ∀ t,HasDerivAt (Z p) (paramShooting b H c k η κ χ (p,clampRect A N (Z p t))) t)
    (hstart : x 0=shootingF b k a ∧ m 0=a)
    (hstate : ∀ t∈Icc 0 T,(x t,m t)∈Icc (0:ℝ) 1 ×ˢ Icc A N)
    (hxd : ∀ t∈Icc 0 T,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t∈Icc 0 T,HasDerivAt m (shootingW b k x m t) t) :
    ∀ t∈Icc 0 T,Z 0 t=(x t,m t) := by
  obtain ⟨K,_,hLip,_⟩ := clampRect_extension (shootingVector b H c k η) A N hAN
    (shootingVector_contDiffOn b H c k η A N hb hA hNb hη)
  let F:=shootingVector b H c k η ∘ clampRect A N
  let W:=fun t=>(x t,m t)
  have hz (t : ℝ) : HasDerivAt (Z 0) (F (Z 0 t)) t := by
    simpa [paramShooting,F,Function.comp_apply] using (hZ 0).2 t
  have hw (t : ℝ) (ht : t∈Icc 0 T) : HasDerivAt W (F (W t)) t := by
    simpa only [F,Function.comp_apply,W,clampRect_eq A N (x t,m t) (hstate t ht),shootingVector,shootingW] using (hxd t ht).prodMk (hmd t ht)
  have h0 : Z 0 0=W 0 := by rw [(hZ 0).1]; simp [W,hstart.1,hstart.2]
  intro t ht
  have hh := dist_le_of_approx_trajectories_ODE
    (v:=fun _ z=>F z) (f:=Z 0) (g:=W)
    (f':=fun t=>F (Z 0 t)) (g':=fun t=>F (W t))
    (a:=0) (b:=T) (K:=K) (εf:=0) (εg:=0) (δ:=0)
    (fun _=>hLip)
    (fun u hu=>(hz u).continuousAt.continuousWithinAt)
    (fun u hu=>(hz u).hasDerivWithinAt)
    (fun u hu=>by simp)
    (fun u hu=>(hw u hu).continuousAt.continuousWithinAt)
    (fun u hu=>(hw u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (fun u hu=>by simp) (by rw [h0,dist_self]) t ht
  have heq : gronwallBound 0 (K:ℝ) (0+0) (t-0)=0 := by
    unfold gronwallBound
    split_ifs <;> simp
  rw [heq] at hh
  exact dist_le_zero.mp hh

end
end ViramelisIV
#print axioms ViramelisIV.clipped_shooting_family_base_matches
