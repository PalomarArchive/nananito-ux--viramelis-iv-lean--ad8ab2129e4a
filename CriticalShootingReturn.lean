module
public import CriticalShootingConfined

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem critical_clipped_shooting_returns (x m : ℝ→ℝ) (A N a b l H c η : ℝ)
    (hb : 0<b ∧ b<1) (hA : 0<A ∧ A<a) (ha : a<l) (hl : l<N ∧ N<b)
    (hk : 0<shootingK0 b ∧ shootingK0 b<1) (hη : 0<η) (hf : activeF b H c l=0)
    (hN : stripPotential b l η a<stripPotential b l η N)
    (hstart : m 0=a ∧ x 0=shootingK0 b)
    (hcx : Continuous x) (hcm : Continuous m) (hxin : ∀ t≥0,0<x t ∧ x t<1)
    (hxd : ∀ t≥0,m t∈Icc A N → HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,m t∈Icc A N → HasDerivAt m (shootingW b (shootingK0 b) x m t) t) :
    (∀ t≥0,m t∈Ioo A N) ∧ ∃ T>0,x T=shootingK0 b ∧ m T=a := by
  obtain ⟨hinside,henergy⟩ := critical_clipped_shooting_confined x m A N a b l H c η hb hA ha hl hk hη hf hN hstart hcm hxin hxd hmd
  have hl' : 0<l ∧ l<b := ⟨by linarith [hA.1,hA.2,ha],lt_trans hl.1 hl.2⟩
  obtain ⟨d,hd,hδB⟩ := entropy_sublevel_interior (shootingK0 b) (stripPotential b l η a-stripPotential b l η l) hk
  have hX : ∀ t≥0,d≤X (x t) := by
    intro t ht
    have he := henergy t ht
    unfold activeEnergy at he
    have hm := hinside t ht
    have hmin : stripPotential b l η l≤stripPotential b l η (m t) := by
      rcases eq_or_ne (m t) l with he|he
      · rw [he]
      · exact (strip_potential_strict_min b H c η (m t) l hb hη
          ⟨lt_trans hA.1 hm.1,by linarith [hm.2,hl.2,hb.2]⟩ ⟨hl'.1,by linarith [hl'.2,hb.2]⟩
          (Or.inr ⟨lt_trans hm.2 hl.2,hl'.2⟩) he).le
    exact hδB (x t) (hxin t ht) (by linarith)
  let u:=fun t=>x t-shootingK0 b
  let v:=fun t=>m t-l
  let C:=fun t=>X (x t)*((2*b-m t-l)/2)/(η*M (m t)*(b-m t))
  let δ:=min (d*(b-l)/(2*η)) 1
  have hδ : 0<δ := lt_min (div_pos (mul_pos hd (sub_pos.mpr hl'.2)) (by positivity)) zero_lt_one
  have hD (t : ℝ) (ht : 0≤t) : 0<η*M (m t)*(b-m t) := by
    have hh := hinside t ht
    unfold M
    exact mul_pos (mul_pos hη (mul_pos (lt_trans hA.1 hh.1) (by linarith [hh.2,hl.2,hb.2]))) (by linarith [hh.2,hl.2])
  have hC : ∀ t≥0,δ≤C t := by
    intro t ht
    have hm := hinside t ht
    have hm' : 0<m t ∧ m t<b := ⟨lt_trans hA.1 hm.1,lt_trans hm.2 hl.2⟩
    have hM : 0≤M (m t) ∧ M (m t)≤1 := by
      unfold M
      exact ⟨mul_nonneg hm'.1.le (by linarith [hm'.2,hb.2]),by nlinarith [sq_nonneg (m t-1/2)]⟩
    have hDen : η*M (m t)*(b-m t)≤η := by
      have h := mul_le_mul hM.2 (show b-m t≤1 by linarith [hb.2,hm'.1]) (by linarith [hm'.2]) (by norm_num : (0:ℝ)≤1)
      nlinarith [mul_le_mul_of_nonneg_left h hη.le]
    have hNum : d*(b-l)/2≤X (x t)*((2*b-m t-l)/2) := by
      have hh := mul_le_mul (hX t ht) (show (b-l)/2≤(2*b-m t-l)/2 by linarith [hm'.2])
        (by linarith [hl'.2]) (le_trans hd.le (hX t ht))
      linarith
    have hh := mul_le_mul_of_nonneg_left hDen (show 0≤d*(b-l)/(2*η) from div_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hl'.2.le)) (by positivity))
    have he : d*(b-l)/(2*η)*η=d*(b-l)/2 := by field_simp [hη.ne']
    have hfinal : d*(b-l)/(2*η)≤C t := by
      unfold C
      apply (le_div_iff₀ (hD t ht)).mpr
      linarith
    exact le_trans (min_le_left _ _) hfinal
  have huD : ∀ t≥0,HasDerivAt u (C t*v t) t := by
    intro t ht
    have hh := hxd t ht (Ioo_subset_Icc_self (hinside t ht))
    convert hh.sub_const (shootingK0 b) using 1
    unfold C v shootingG
    have hF : activeF b H c (m t)=(m t-l)*(2*b-m t-l)/2 := by unfold activeF at *; nlinarith
    rw [hF]
    ring
  have hvD : ∀ t≥0,HasDerivAt v (-(1:ℝ)*u t) t := by
    intro t ht
    have hh := hmd t ht (Ioo_subset_Icc_self (hinside t ht))
    convert hh.sub_const l using 1
    unfold u shootingW
    rw [shootingF_critical_constant]
    ring
  have hbound : ∀ t≥0,|u t|≤1 ∧ |v t|≤1 := by
    intro t ht
    have hm := hinside t ht
    have hx := hxin t ht
    constructor
    · unfold u
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,hk.1,hk.2]
    · unfold v
      rw [abs_le]
      constructor <;> linarith [hm.1,hm.2,hA.1,hl'.1,hl'.2,hl.2,hb.2]
  obtain ⟨t₁,t₂,t₃,t₄,h₁,h₂,h₃,h₄,_,_,_,_,_,_,hxu,hmv⟩ :=
    rotating_four_crossings u v C (fun _=>1) 0 δ 1 hδ
      (by unfold u v; rw [hstart.1,hstart.2]; exact ⟨sub_self _,sub_neg.mpr ha⟩)
      (hcx.sub continuous_const) (hcm.sub continuous_const) hC (fun _ _=>min_le_right _ _) hbound huD hvD
  have ht : 0<t₄ := by linarith
  have hxt : x t₄=shootingK0 b := by unfold u at hxu; linarith
  have hml : m t₄<l := by unfold v at hmv; linarith
  have he := henergy t₄ ht.le
  rw [hxt,activeEnergy,entropy_self_zero,zero_add] at he
  have hpot : stripPotential b l η (m t₄)=stripPotential b l η a := by linarith
  have hm := (strip_potential_strict_anti_lower b l η hb hη hl').injOn
    ⟨lt_trans hA.1 (hinside t₄ ht.le).1,hml⟩ ⟨by linarith [hA.1,hA.2],ha⟩ hpot
  exact ⟨hinside,t₄,ht,hxt,hm⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_clipped_shooting_returns
