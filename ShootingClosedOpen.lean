module
public import ShootingReturningFamily
public import ShootingLowerFamily

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem shooting_closed_parameter_family_open (Z : ℝ→ℝ→ℝ×ℝ) (A N a b l H c η hi : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A ∧ A<a) (ha : 0<a ∧ a<l) (hl : l<N ∧ N<b)
    (hab : 2*b=1+a) (hη : 0<η) (hf : activeF b H c l=0)
    (hhi : hi∈Ioo (shootingDl a l) (shootingK0 b))
    (hZ : ∀ j,Z j 0=(shootingF b j a,a) ∧
      ∀ t,HasDerivAt (Z j) (clippedShootingField A N b H c j η (Z j t)) t) :
    let p:=clampReal (shootingDl a l) hi
    let m:=fun k t=>(Z (p k) t).2
    let n:=fun k=>shootingN a (p k)
    IsOpen (robustEscape m n a) ∧ IsOpen (robustReturn m n a) := by
  dsimp only
  let p:=clampReal (shootingDl a l) hi
  let m:=fun k t=>(Z (p k) t).2
  let n:=fun k=>shootingN a (p k)
  have hhi1 : hi<1 := by
    have hh := shooting_parameter_geometry a b l hi ha (lt_trans hl.1 hl.2) hb.2 hab hhi
    exact hh.2.2.2.1
  have hp : ∀ k,p k∈Icc (shootingDl a l) hi := fun k=>clampReal_mem _ _ k hhi.1.le
  have hP : Continuous p := (clampReal_lipschitz _ _).continuous
  have hn : Continuous n := (shootingN_continuous_below_one a).comp_continuous hP (fun k=>lt_of_le_of_lt (hp k).2 hhi1)
  have hc : ∀ k,Continuous (m k) := fun k=>continuous_snd.comp (continuous_iff_continuousAt.mpr fun t=>((hZ (p k)).2 t).continuousAt)
  have hAN : A≤N := by linarith [hA.2,ha.2,hl.1]
  have hcontract (j k : ℝ) : |p j-p k|≤|j-k| := by
    have hh := (clampReal_lipschitz (shootingDl a l) hi).dist_le_mul j k
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hh
  have hdep : ∀ k T, 0<T → ∃ C≥0,∀ j t,t∈Icc 0 T → |m j t-m k t|≤C*|j-k| := by
    intro k T hT
    obtain ⟨C,hC,hCB⟩ := clipped_shooting_parameter_bound Z A N b H c η a (p k) T hb hA.1 hAN hl.2 hη ha.1
      (lt_trans ha.2 (lt_trans hl.1 hl.2)) hT.le hZ
    refine ⟨C,hC,?_⟩
    intro j t ht
    have hh:=hCB (p j) t ht
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hh
    exact le_trans (le_trans (le_max_right _ _) hh) (mul_le_mul_of_nonneg_left (hcontract j k) hC)
  have hFa : ∀ k,0<shootingF b (p k) a ∧ shootingF b (p k) a<1 := by
    intro k
    rcases eq_or_lt_of_le (hp k).1 with h|h
    · rw [←h]
      have hh := shooting_Dl_parameters a b l ha (lt_trans hl.1 hl.2) hb.2 hab
      exact hh.2.2.2
    · have h' : p k∈Ioo (shootingDl a l) (shootingK0 b) := ⟨h,lt_of_le_of_lt (hp k).2 hhi.2⟩
      have hh := shooting_parameter_geometry a b l (p k) ha (lt_trans hl.1 hl.2) hb.2 hab h'
      exact ⟨lt_trans (by linarith [hh.1]) hh.2.2.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.2.2⟩
  have hdepart : ∀ k T,0<T → ∃ d∈Ioo 0 T,∃ ε>0,∀ j,|j-k|<ε → ∀ t∈Ioc 0 d,a<m j t := by
    intro k T hT
    obtain ⟨d,hd,ε,hε,hD⟩ := clipped_shooting_uniform_departure Z A N a b l H c η (p k) T hb hA.1 hA.2 ha
      (lt_trans ha.2 hl.1) hl.2 (lt_trans hl.1 hl.2) hη hT hf (hFa k) hZ
    exact ⟨d,hd,ε,hε,fun j hj t ht=>hD (p j) (lt_of_le_of_lt (hcontract j k) hj) t ht⟩
  exact ⟨robust_escape_open_of_uniform_departure m n a hc hn hdep hdepart,robust_return_open m n a hc hn hdep⟩

end
end ViramelisIV
#print axioms ViramelisIV.shooting_closed_parameter_family_open
