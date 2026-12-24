module
public import ClampedODE
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

def clippedShootingField (A N b H c k η : ℝ) : ℝ×ℝ→ℝ×ℝ :=
  shootingVector b H c k η ∘ clampRect A N

theorem shooting_parameter_field_difference (A N b H c k j η : ℝ)
    (hA : 0<A) (hAN : A≤N) (hNb : N<b) (z : ℝ×ℝ) :
    dist (clippedShootingField A N b H c k η z) (clippedShootingField A N b H c j η z)≤
      (N/(b-N))*|k-j| := by
  let m:=clampReal A N z.2
  have hm := clampReal_mem A N z.2 hAN
  have hm0 : 0≤m := le_trans hA.le hm.1
  have hmb : m<b := lt_of_le_of_lt hm.2 hNb
  have hH : 0≤shootingH b m ∧ shootingH b m≤N/(b-N) := by
    unfold shootingH
    exact ⟨div_nonneg hm0 (sub_nonneg.mpr hmb.le),
      (div_le_div_iff₀ (sub_pos.mpr hmb) (sub_pos.mpr hNb)).mpr (by
        nlinarith [mul_nonneg (show 0≤b by linarith [hA,hAN,hNb]) (sub_nonneg.mpr hm.2)])⟩
  have hdiff : shootingF b k m-shootingF b j m=(j-k)*shootingH b m := by unfold shootingF; ring
  simp only [clippedShootingField,shootingVector,Function.comp_apply,clampRect]
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq]
  have he : shootingF b k (clampReal A N z.2)-clampReal 0 1 z.1-
      (shootingF b j (clampReal A N z.2)-clampReal 0 1 z.1)=(j-k)*shootingH b m := by
    dsimp [m] at hdiff
    linarith
  rw [he,abs_mul,abs_sub_comm j k,abs_of_nonneg hH.1]
  nlinarith [mul_le_mul_of_nonneg_left hH.2 (abs_nonneg (k-j))]

theorem shooting_parameter_initial_difference (a b k j : ℝ) (ha : 0<a) (hab : a<b) :
    dist ((shootingF b k a,a):ℝ×ℝ) (shootingF b j a,a)= (a/(b-a))*|k-j| := by
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq]
  have h : shootingF b k a-shootingF b j a=(j-k)*shootingH b a := by unfold shootingF; ring
  rw [h,abs_mul,abs_sub_comm j k]
  have hA : 0≤shootingH b a := by unfold shootingH; exact div_nonneg ha.le (sub_nonneg.mpr hab.le)
  rw [abs_of_nonneg hA,shootingH,mul_comm]

theorem clipped_shooting_family_exists (A N b H c η a : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A) (hAN : A≤N) (hNb : N<b) (hη : 0<η) :
    ∃ Z : ℝ→ℝ→ℝ×ℝ, ∀ k, Z k 0=(shootingF b k a,a) ∧
      ∀ t,HasDerivAt (Z k) (clippedShootingField A N b H c k η (Z k t)) t := by
  have hex (k : ℝ) : ∃ z : ℝ→ℝ×ℝ, z 0=(shootingF b k a,a) ∧
      ∀ t,HasDerivAt z (clippedShootingField A N b H c k η (z t)) t := by
    obtain ⟨K,L,hLip,hBound⟩ := clampRect_extension (shootingVector b H c k η) A N hAN
      (shootingVector_contDiffOn b H c k η A N hb hA hNb hη)
    exact bounded_lipschitz_ode_global (clippedShootingField A N b H c k η) (shootingF b k a,a) K L hLip hBound
  choose Z hZ using hex
  exact ⟨Z,hZ⟩

theorem clipped_shooting_parameter_bound (Z : ℝ→ℝ→ℝ×ℝ) (A N b H c η a j T : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A) (hAN : A≤N) (hNb : N<b) (hη : 0<η)
    (ha : 0<a) (hab : a<b) (hT : 0≤T)
    (hZ : ∀ k,Z k 0=(shootingF b k a,a) ∧
      ∀ t,HasDerivAt (Z k) (clippedShootingField A N b H c k η (Z k t)) t) :
    ∃ C : ℝ,0≤C ∧ ∀ k t,t∈Icc 0 T → dist (Z k t) (Z j t)≤C*|k-j| := by
  obtain ⟨K,L,hLip,_⟩ := clampRect_extension (shootingVector b H c j η) A N hAN
    (shootingVector_contDiffOn b H c j η A N hb hA hNb hη)
  let d:=a/(b-a)
  let e:=N/(b-N)
  have hd : 0≤d := div_nonneg ha.le (sub_nonneg.mpr hab.le)
  have he : 0≤e := div_nonneg (le_trans hA.le hAN) (sub_nonneg.mpr hNb.le)
  have hest (k t : ℝ) (ht : t∈Icc 0 T) :
      dist (Z k t) (Z j t)≤gronwallBound (d*|k-j|) K (e*|k-j|) t := by
    have hh := dist_le_of_approx_trajectories_ODE
      (v:=fun _ z=>clippedShootingField A N b H c j η z)
      (f:=Z k) (g:=Z j) (f':=fun t=>clippedShootingField A N b H c k η (Z k t))
      (g':=fun t=>clippedShootingField A N b H c j η (Z j t))
      (a:=0) (b:=T) (K:=K) (εf:=e*|k-j|) (εg:=0) (δ:=d*|k-j|)
      (fun _=>hLip)
      (fun u hu=>((hZ k).2 u).continuousAt.continuousWithinAt)
      (fun u hu=>((hZ k).2 u).hasDerivWithinAt)
      (fun u hu=>shooting_parameter_field_difference A N b H c k j η hA hAN hNb (Z k u))
      (fun u hu=>((hZ j).2 u).continuousAt.continuousWithinAt)
      (fun u hu=>((hZ j).2 u).hasDerivWithinAt)
      (fun u hu=>by simp)
      (by rw [(hZ k).1,(hZ j).1,shooting_parameter_initial_difference a b k j ha hab])
      t ht
    simpa only [add_zero,sub_zero] using hh
  by_cases hK : (K:ℝ)=0
  · refine ⟨d+e*T,by positivity,?_⟩
    intro k t ht
    have h := hest k t ht
    rw [hK,gronwallBound_K0] at h
    have hh := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg he (abs_nonneg (k-j)))
    dsimp only [Pi.add_apply,Pi.mul_apply] at h
    nlinarith
  · have hK0 : 0<(K:ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK)
    let C:=d*Real.exp ((K:ℝ)*T)+e/(K:ℝ)*(Real.exp ((K:ℝ)*T)-1)
    have hExp : 1≤Real.exp ((K:ℝ)*T) := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (mul_nonneg K.coe_nonneg hT)
    have hC : 0≤C := add_nonneg (mul_nonneg hd (Real.exp_pos _).le) (mul_nonneg (div_nonneg he K.coe_nonneg) (sub_nonneg.mpr hExp))
    refine ⟨C,hC,?_⟩
    intro k t ht
    have h := hest k t ht
    have hmono := gronwallBound_mono (mul_nonneg hd (abs_nonneg (k-j))) (mul_nonneg he (abs_nonneg (k-j))) K.coe_nonneg ht.2
    have hh := le_trans h hmono
    rw [gronwallBound_of_K_ne_0 hK] at hh
    unfold C
    have hr : e*|k-j|/(K:ℝ)=e/(K:ℝ)*|k-j| := by ring
    rw [hr] at hh
    nlinarith only [hh]

end
end ViramelisIV
#print axioms ViramelisIV.shooting_parameter_field_difference
#print axioms ViramelisIV.shooting_parameter_initial_difference
#print axioms ViramelisIV.clipped_shooting_family_exists
#print axioms ViramelisIV.clipped_shooting_parameter_bound
