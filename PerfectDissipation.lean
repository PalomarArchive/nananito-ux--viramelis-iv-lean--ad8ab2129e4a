module
public import PerfectSignalLimits

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def perfectXVel (c x m : ℝ) : ℝ := X x*(m*(1-m)/2-c)
def perfectMVel (η k x m : ℝ) : ℝ := η*M m*activeB (1/2) k x m

def perfectMAccel (η k c x m : ℝ) : ℝ :=
  η*((1-2*m)*perfectMVel η k x m*activeB (1/2) k x m+
    M m*(-k*perfectMVel η k x m+perfectXVel c x m*(m-1/2)+x*perfectMVel η k x m))

theorem compact_square_bound (F : ℝ→ℝ→ℝ)
    (hF : Continuous (fun z : ℝ×ℝ=>F z.1 z.2)) :
    ∃ C : ℝ, 0≤C ∧ ∀ x m : ℝ, 0≤x → x≤1 → 0≤m → m≤1 → |F x m|≤C := by
  let S : Set (ℝ×ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hca := hc.image hF.abs
  obtain ⟨C,hC⟩ := hca.bddAbove
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x m hx hx1 hm hm1
  exact le_trans (hC ⟨(x,m),⟨⟨hx,hx1⟩,⟨hm,hm1⟩⟩,rfl⟩) (le_max_left _ _)

theorem perfectMVel_bound (η k : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x m : ℝ, 0≤x → x≤1 → 0≤m → m≤1 → |perfectMVel η k x m|≤C := by
  apply compact_square_bound
  unfold perfectMVel M activeB
  fun_prop

theorem perfectMAccel_bound (η k c : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x m : ℝ, 0≤x → x≤1 → 0≤m → m≤1 → |perfectMAccel η k c x m|≤C := by
  apply compact_square_bound
  unfold perfectMAccel perfectMVel perfectXVel M X activeB
  fun_prop

theorem perfectMVel_derivative (x m : ℝ→ℝ) (t η k c : ℝ)
    (hxd : HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : HasDerivAt m (perfectMVel η k (x t) (m t)) t) :
    HasDerivAt (fun z=>perfectMVel η k (x z) (m z)) (perfectMAccel η k c (x t) (m t)) t := by
  have hm := hmd.mul (hmd.const_sub 1)
  have hB := ((hmd.const_mul k).const_sub (1/2)).add (hxd.mul (hmd.sub_const (1/2)))
  have hh := (hm.mul hB).const_mul η
  convert hh using 1
  · funext z
    unfold perfectMVel M activeB
    simp only [Pi.mul_apply,Pi.add_apply]
    ring
  · unfold perfectMAccel M activeB
    simp only [Pi.mul_apply,Pi.add_apply]
    ring

theorem perfect_signal_convergence_from_dissipation (x m : ℝ→ℝ) (s η k c p r δ : ℝ)
    (hη : 0<η) (hδ : 0<δ) (hp : 0≤p ∧ p≤1) (hr : 0<r ∧ r<1) (hrb : r≠1/2)
    (heq : activeB (1/2) k p r=0)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η k (x t) (m t)) t)
    (hterm1 : ∀ z, 0<z → z<1 → (z-p)*(r*(1-r)/2-c)≤0)
    (hterm2 : ∀ z, 0<z → z<1 → (z+p)/2-k≤-δ) :
    Tendsto x atTop (𝓝 p) ∧ Tendsto m atTop (𝓝 r) := by
  let V := fun t=>binaryEntropyGap p (x t)+binaryEntropyGap r (m t)/η
  let W := fun t=>(x t-p)*(r*(1-r)/2-c)+((x t+p)/2-k)*(m t-r)^2
  let g := fun t=>perfectMVel η k (x t) (m t)
  have hV : ∀ t≥s, HasDerivAt V (W t) t := by
    intro t ht
    exact perfect_energy_derivative x m t c k η p r hη (hstate t ht).1 (hstate t ht).2 heq (hxd t ht) (hmd t ht)
  have hVb : ∀ t≥s, 0≤V t := by
    intro t ht
    exact add_nonneg (entropy_nonnegative p (x t) hp (hstate t ht).1)
      (div_nonneg (entropy_nonnegative r (m t) ⟨hr.1.le,hr.2.le⟩ (hstate t ht).2) hη.le)
  obtain ⟨C,hC,hCb⟩ := perfectMVel_bound η k
  have hgB : ∀ t≥s, |g t|≤C := by
    intro t ht
    have hh := hstate t ht
    exact hCb (x t) (m t) hh.1.1.le hh.1.2.le hh.2.1.le hh.2.2.le
  have hdrop : ∀ t≥s, W t≤ -δ*(m t-r)^2 := by
    intro t ht
    have hx := (hstate t ht).1
    have h1 := hterm1 (x t) hx.1 hx.2
    have h2 := mul_le_mul_of_nonneg_right (hterm2 (x t) hx.1 hx.2) (sq_nonneg (m t-r))
    unfold W
    linarith
  have hm := lyapunov_quadratic_convergence m V g W s r δ C 0 hδ hC hmd hV hgB hVb hdrop
  obtain ⟨D,hD,hDb⟩ := perfectMAccel_bound η k c
  have hgD : ∀ t≥s, HasDerivAt g (perfectMAccel η k c (x t) (m t)) t :=
    fun t ht=>perfectMVel_derivative x m t η k c (hxd t ht) (hmd t ht)
  have hgDb : ∀ t≥s, |perfectMAccel η k c (x t) (m t)|≤D := by
    intro t ht
    have hh := hstate t ht
    exact hDb (x t) (m t) hh.1.1.le hh.1.2.le hh.2.1.le hh.2.2.le
  have hg0 := derivative_converges_zero m g (fun t=>perfectMAccel η k c (x t) (m t)) s r D hD hmd hgD hgDb hm
  refine ⟨?_,hm⟩
  have hMr : η*M r≠0 := by unfold M; exact (mul_pos hη (mul_pos hr.1 (sub_pos.mpr hr.2))).ne'
  have hM : Tendsto (fun t=>η*M (m t)) atTop (𝓝 (η*M r)) := by
    have hc : Continuous (fun u=>η*M u) := by unfold M; fun_prop
    exact hc.continuousAt.tendsto.comp hm
  have hsplit := hg0.div hM hMr
  have hsub := hsplit.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1/2:ℝ)) atTop (𝓝 (1/2)))
  have hnum := hsub.add (hm.const_mul k)
  have hden := hm.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1/2:ℝ)) atTop (𝓝 (1/2)))
  have hquot := hnum.div hden (sub_ne_zero.mpr hrb)
  have hval : (0/(η*M r)-1/2+k*r)/(r-1/2)=p := by
    simp only [zero_div,zero_sub]
    apply (div_eq_iff (sub_ne_zero.mpr hrb)).mpr
    unfold activeB at heq
    linarith
  rw [hval] at hquot
  apply hquot.congr'
  have hne : ∀ᶠ t : ℝ in atTop, m t≠1/2 := by
    have HH := (Metric.tendsto_nhds.mp hm) |r-1/2| (abs_pos.mpr (sub_ne_zero.mpr hrb))
    filter_upwards [HH] with t ht
    intro h
    rw [h,Real.dist_eq,abs_sub_comm] at ht
    exact (lt_irrefl _) ht
  filter_upwards [eventually_ge_atTop s,hne] with t ht hne'
  change (g t/(η*M (m t))-1/2+k*m t)/(m t-1/2)=x t
  have hh := (hstate t ht).2
  have hMn : η*M (m t)≠0 := by unfold M; exact (mul_pos hη (mul_pos hh.1 (sub_pos.mpr hh.2))).ne'
  dsimp [g,perfectMVel]
  rw [mul_div_cancel_left₀ _ hMn]
  apply (div_eq_iff (sub_ne_zero.mpr hne')).mpr
  unfold activeB
  ring

end
end ViramelisIV
#print axioms ViramelisIV.compact_square_bound
#print axioms ViramelisIV.perfectMVel_bound
#print axioms ViramelisIV.perfectMAccel_bound
#print axioms ViramelisIV.perfectMVel_derivative
#print axioms ViramelisIV.perfect_signal_convergence_from_dissipation
