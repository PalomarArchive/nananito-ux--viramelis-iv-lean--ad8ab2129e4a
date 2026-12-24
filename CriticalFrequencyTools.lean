module
public import RotatingScaledReturn
public import CriticalEnergyShrink

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem angular_frequency_tolerance (ω ε:ℝ) (hw:0<ω) (he:0<ε) :
    ∃ d∈Ioo (0:ℝ) ω,∀ P:ℝ, (ω-d)*P≤2*Real.pi → 2*Real.pi≤(ω+d)*P →
      |P-2*Real.pi/ω|<ε := by
  let d:=min (ω/2) (ε*ω^2/(8*Real.pi))
  have hd:0<d:=lt_min (by positivity) (div_pos (mul_pos he (sq_pos_of_pos hw)) (mul_pos (by norm_num) Real.pi_pos))
  have hdw:d≤ω/2 := min_le_left _ _
  have hde:d≤ε*ω^2/(8*Real.pi) := min_le_right _ _
  have hdπ: 8*Real.pi*d≤ε*ω^2 := by
    have hh:=(le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<8) Real.pi_pos)).mp hde
    linarith
  refine ⟨d,⟨hd,by linarith⟩,?_⟩
  intro P hl hh
  have Ppos:0<P := by
    by_contra hn
    push Not at hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos (show 0≤ω+d by linarith) hn
    linarith [Real.pi_pos]
  have hP:P≤4*Real.pi/ω := by
    apply (le_div_iff₀ hw).mpr
    have hmul:=mul_le_mul_of_nonneg_right (show ω/2≤ω-d by linarith) Ppos.le
    nlinarith
  have hPd:d*P≤ε*ω/2 := by
    have h1:=mul_le_mul_of_nonneg_left hP hd.le
    have h2: d*(4*Real.pi/ω)≤ε*ω/2 := by
      apply (le_div_iff₀ hw).mp at hP
      have hh': d*(4*Real.pi/ω)*ω=d*(4*Real.pi) := by field_simp [hw.ne']
      apply (le_of_mul_le_mul_right ?_ hw)
      rw [hh']
      nlinarith only [hdπ]
    exact h1.trans h2
  have hv: |P-2*Real.pi/ω|≤ε/2 := by
    rw [abs_le]
    constructor
    · apply (le_of_mul_le_mul_right ?_ hw)
      have hdiv:2*Real.pi/ω*ω=2*Real.pi := by field_simp [hw.ne']
      nlinarith only [hh,hPd,hdiv]
    · apply (le_of_mul_le_mul_right ?_ hw)
      have hdiv:2*Real.pi/ω*ω=2*Real.pi := by field_simp [hw.ne']
      nlinarith only [hl,hPd,hdiv]
  linarith

theorem critical_scaled_freq (a b:ℝ) (ha:0<a) (hb:0<b) :
    Real.sqrt b/Real.sqrt a*a=Real.sqrt a*Real.sqrt b ∧
    Real.sqrt a/Real.sqrt b*b=Real.sqrt a*Real.sqrt b := by
  have ha':0<Real.sqrt a:=Real.sqrt_pos.2 ha
  have hb':0<Real.sqrt b:=Real.sqrt_pos.2 hb
  have asq:=Real.sq_sqrt ha.le
  have bsq:=Real.sq_sqrt hb.le
  constructor
  · calc
      Real.sqrt b/Real.sqrt a*a = Real.sqrt b/Real.sqrt a*(Real.sqrt a)^2 := by rw [asq]
      _ = Real.sqrt a*Real.sqrt b := by field_simp [ha'.ne']
  · calc
      Real.sqrt a/Real.sqrt b*b = Real.sqrt a/Real.sqrt b*(Real.sqrt b)^2 := by rw [bsq]
      _ = Real.sqrt a*Real.sqrt b := by field_simp [hb'.ne']

theorem continuous_coeff_pair_near (f g:ℝ×ℝ→ℝ) (k r ω d:ℝ)
    (hf:Continuous f) (hg:Continuous g) (hf0:f (k,r)=ω) (hg0:g (k,r)=ω) (hd:0<d) :
    ∃ e>0,∀ x m:ℝ, |x-k|<e → |m-r|<e →
      (ω-d≤f (x,m) ∧ f (x,m)≤ω+d) ∧ (ω-d≤g (x,m) ∧ g (x,m)≤ω+d) := by
  obtain ⟨e₁,he₁,h₁⟩:=Metric.continuousAt_iff.mp (hf.continuousAt : ContinuousAt f (k,r)) d hd
  obtain ⟨e₂,he₂,h₂⟩:=Metric.continuousAt_iff.mp (hg.continuousAt : ContinuousAt g (k,r)) d hd
  refine ⟨min e₁ e₂,lt_min he₁ he₂,?_⟩
  intro x m hx hm
  have hdist:dist (x,m) (k,r)<min e₁ e₂ := by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]; exact ⟨hx,hm⟩
  have h1:=h₁ (lt_of_lt_of_le hdist (min_le_left _ _))
  have h2:=h₂ (lt_of_lt_of_le hdist (min_le_right _ _))
  rw [Real.dist_eq,hf0,abs_lt] at h1
  rw [Real.dist_eq,hg0,abs_lt] at h2
  exact ⟨⟨by linarith [h1.1],by linarith [h1.2]⟩,⟨by linarith [h2.1],by linarith [h2.2]⟩⟩

end
end ViramelisIV
#print axioms ViramelisIV.angular_frequency_tolerance
#print axioms ViramelisIV.critical_scaled_freq
#print axioms ViramelisIV.continuous_coeff_pair_near
