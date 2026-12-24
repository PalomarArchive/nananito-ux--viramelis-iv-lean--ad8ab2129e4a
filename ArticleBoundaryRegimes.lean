module
public import ArticleACHighCost
public import ArticleJointCriticalSmooth

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem boundary_verification_field (a c x:ℝ) (ha:0≤a) :
    X x*fullF a c 0= -c*X x ∧ X x*fullF a c 1= -c*X x := by
  constructor
  · rw [fullF_inactive a c 0 ha]
    ring
  · unfold fullF fullGain
    ring

theorem boundary_zero_verification_normal (a b k m B:ℝ)
    (hB:fullFilippovNormal a b k 0 m B) :
    B=inactiveB k m := by
  rcases lt_trichotomy m a with h|h|h
  · exact hB.1 h
  · have hh:=hB.2.2 h
    unfold activeB inactiveB at *
    linarith
  · rw [hB.2.1 h]
    unfold activeB inactiveB
    ring

theorem boundary_full_verification_active_factor (a b k m B:ℝ) (hab:2*b=1+a)
    (hm:a<m) (hB:fullFilippovNormal a b k 1 m B) :
    B=(1-k)*m-a/2 := by
  rw [hB.2.1 hm]
  unfold activeB
  nlinarith

theorem boundary_full_verification_wall_stationary (a b k:ℝ) (ha:0<a) (hab:2*b=1+a) :
    fullFilippovNormal a b k 1 a 0 ↔ 1/2≤k ∧ k≤1/(2*a) := by
  unfold fullFilippovNormal activeB inactiveB
  constructor
  · intro h
    have hh:=h.2.2 rfl
    refine ⟨?_,?_⟩
    · by_contra hn
      push Not at hn
      nlinarith [mul_pos (sub_pos.mpr hn) ha]
    · apply (le_div_iff₀ (by positivity)).mpr
      linarith
  · intro h
    refine ⟨fun h'=>False.elim ((not_lt_of_ge le_rfl) h'),fun h'=>False.elim ((not_lt_of_ge le_rfl) h'),fun _=>⟨?_,?_⟩⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.1) ha.le]
    · have hh := (le_div_iff₀ (show 0<2*a by positivity)).mp h.2
      linarith

theorem boundary_perfect_signal_factor (k m B:ℝ) (hm:0<m) (hB:fullFilippovNormal 0 (1/2) k 1 m B) :
    B=(1-k)*m := by
  have hh:=boundary_full_verification_active_factor 0 (1/2) k m B (by norm_num) hm hB
  simpa only [zero_div,sub_zero] using hh

theorem boundary_uninformative_normal (k x m B:ℝ) (hm:m≤1)
    (hB:fullFilippovNormal 1 1 k x m B) :
    B=inactiveB k m := by
  rcases hm.eq_or_lt with h|h
  · have hh:=hB.2.2 h
    rw [h] at hh ⊢
    unfold activeB inactiveB at hh
    unfold inactiveB
    simp only [sub_self,mul_zero,add_zero] at hh
    exact le_antisymm hh.2 hh.1
  · exact hB.1 h

theorem periodic_tail_interior_cannot_tend_boundary (x:ℝ→ℝ) (s P:ℝ)
    (hP:0<P) (hxs:x s<1) (hper:∀ t≥s,x (t+P)=x t)
    (hlim:Tendsto x atTop (𝓝 1)) : False := by
  have hseq (n:ℕ) : x (s+(n:ℝ)*P)=x s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,show s+((n:ℝ)+1)*P=s+(n:ℝ)*P+P by ring,
        hper _ (by have hh:=mul_nonneg (show 0≤(n:ℝ) by positivity) hP.le; linarith),ih]
  obtain ⟨T,hT⟩:=eventually_atTop.mp ((tendsto_order.mp hlim).1 ((x s+1)/2) (by linarith))
  obtain ⟨n,hn⟩:=exists_nat_gt ((T-s)/P)
  have hnT:T≤s+(n:ℝ)*P := by
    have hh:=(div_lt_iff₀ hP).mp hn
    linarith
  have hh:=hT _ hnT
  rw [hseq] at hh
  linarith

end
end ViramelisIV
#print axioms ViramelisIV.boundary_verification_field
#print axioms ViramelisIV.boundary_zero_verification_normal
#print axioms ViramelisIV.boundary_full_verification_active_factor
#print axioms ViramelisIV.boundary_full_verification_wall_stationary
#print axioms ViramelisIV.boundary_perfect_signal_factor
#print axioms ViramelisIV.boundary_uninformative_normal
#print axioms ViramelisIV.periodic_tail_interior_cannot_tend_boundary
