module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section


namespace ViramelisIV

noncomputable section

def accuracy (p q t0 t1 : ℝ) : ℝ :=
  (max t0 (1-p-q+t1) + max (p-t0) (q-t1) +
    max (q-t0) (p-t1) + max (1-p-q+t0) t1) / 2

def selectionGain (q m : ℝ) : ℝ :=
  (1-m) * max 0 (q-1+m/2)

def leftThreshold (q : ℝ) : ℝ := 2*(1-q)
def center (q : ℝ) : ℝ := 3/2-q
def height (q : ℝ) : ℝ := (q-1/2)^2/2

theorem max_eq_abs (a b : ℝ) :
    max a b = (a+b+|a-b|)/2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem abs_pair_pos (u d : ℝ) (hu : 0 ≤ u) :
    |d+u|+|d-u| = 2*max u |d| := by
  by_cases h : d ≤ u
  · by_cases h' : -u ≤ d
    · have hdu : |d| ≤ u := abs_le.mpr ⟨h', h⟩
      rw [abs_of_nonneg (by linarith : 0 ≤ d+u),
        abs_of_nonpos (sub_nonpos.mpr h), max_eq_left hdu]
      ring
    · have hd : d < -u := lt_of_not_ge h'
      have hdu : u ≤ |d| := by rw [abs_of_nonpos (by linarith : d ≤ 0)]; linarith
      rw [abs_of_nonpos (by linarith : d+u ≤ 0), abs_of_nonpos (sub_nonpos.mpr h),
        max_eq_right hdu, abs_of_nonpos (by linarith : d ≤ 0)]
      ring
  · have hd : u < d := lt_of_not_ge h
    have hdu : u ≤ |d| := by rw [abs_of_nonneg (by linarith : 0 ≤ d)]; linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ d+u), abs_of_nonneg (by linarith : 0 ≤ d-u),
      max_eq_right hdu, abs_of_nonneg (by linarith : 0 ≤ d)]
    ring

theorem abs_pair (u d : ℝ) :
    |d+u|+|d-u| = 2*max |u| |d| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]; exact abs_pair_pos u d h
  · have hh := abs_pair_pos (-u) d (neg_nonneg.mpr h)
    rw [abs_of_nonpos h]
    convert hh using 1; ring_nf

theorem accuracy_formula (p q t0 t1 : ℝ) :
    accuracy p q t0 t1 =
      (1+max |p+q-1| |t0-t1|+max |p-q| |t0-t1|)/2 := by
  unfold accuracy
  rw [max_eq_abs t0 (1-p-q+t1), max_eq_abs (p-t0) (q-t1),
    max_eq_abs (q-t0) (p-t1), max_eq_abs (1-p-q+t0) t1]
  have h1 := abs_pair (p+q-1) (t0-t1)
  have h2 := abs_pair (p-q) (t1-t0)
  rw [show t0-(1-p-q+t1) = t0-t1+(p+q-1) by ring,
      show 1-p-q+t0-t1 = t0-t1-(p+q-1) by ring,
      show p-t0-(q-t1) = t1-t0+(p-q) by ring,
      show q-t0-(p-t1) = t1-t0-(p-q) by ring]
  rw [show |t1-t0| = |t0-t1| by rw [abs_sub_comm]] at h2
  linarith

theorem symmetric_accuracy (p q t0 t1 : ℝ) (hp : 1/2 ≤ p) (hq : 1/2 ≤ q) :
    accuracy p q t0 t1 =
      (1+max (p+q-1) |t0-t1|+max |p-q| |t0-t1|)/2 := by
  rw [accuracy_formula, abs_of_nonneg (by linarith : 0 ≤ p+q-1)]

theorem accuracy_robust_iff (p q t0 t1 : ℝ) (hp : 1/2 ≤ p) (hq : 1/2 ≤ q) :
    accuracy p q t0 t1 = max p q ↔ |t0-t1| ≤ |p-q| := by
  rw [symmetric_accuracy p q t0 t1 hp hq, max_eq_abs p q]
  have h : |p-q| ≤ p+q-1 := abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · intro he
    have h1 := le_max_left (p+q-1) |t0-t1|
    have h2 := le_max_right |p-q| |t0-t1|
    linarith
  · intro hd
    rw [max_eq_left (le_trans hd h), max_eq_left hd]
    ring

theorem gain_below (q m : ℝ) (h : m ≤ leftThreshold q) :
    selectionGain q m = 0 := by
  unfold leftThreshold at h
  unfold selectionGain
  rw [max_eq_left (by linarith : q-1+m/2 ≤ 0)]
  ring

theorem gain_above (q m : ℝ) (h : leftThreshold q ≤ m) :
    selectionGain q m = height q - (m-center q)^2/2 := by
  unfold leftThreshold at h
  unfold selectionGain height center
  rw [max_eq_right (by linarith : 0 ≤ q-1+m/2)]
  ring

theorem gain_bound (q m : ℝ) :
    selectionGain q m ≤ height q := by
  rcases le_total m (leftThreshold q) with h | h
  · rw [gain_below q m h]; unfold height; positivity
  · rw [gain_above q m h]
    nlinarith [sq_nonneg (m-center q)]

theorem gain_maximum (q : ℝ) (hq : 1/2 ≤ q) :
    selectionGain q (center q) = height q := by
  rw [gain_above q (center q) (by unfold leftThreshold center; linarith)]
  ring

theorem positive_selection_interval (q m c : ℝ) (hq : 1/2 < q) (hc : 0 < c)
    (hl : c < height q) :
    c < selectionGain q m ↔
      center q - Real.sqrt (2*(height q-c)) < m ∧
        m < center q + Real.sqrt (2*(height q-c)) := by
  have hpos : 0 < 2*(height q-c) := by linarith
  have hs : 0 < Real.sqrt (2*(height q-c)) := Real.sqrt_pos.2 hpos
  have hsq := Real.sq_sqrt hpos.le
  have hleft : leftThreshold q < center q - Real.sqrt (2*(height q-c)) := by
    have hroot : Real.sqrt (2*(height q-c)) < q-1/2 := by
      by_contra! h
      have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt (2*(height q-c))+(q-1/2) by linarith)
      have hsq' : Real.sqrt (2*(height q-c)) ^ 2 = (q-1/2)^2 - 2*c := by
        rw [hsq]
        unfold height
        ring
      nlinarith [hsq']
    unfold leftThreshold center
    linarith
  constructor
  · intro hg
    have ha : leftThreshold q ≤ m := by
      by_contra! h
      rw [gain_below q m h.le] at hg
      linarith
    rw [gain_above q m ha] at hg
    constructor
    · by_contra! h
      have hh := mul_nonneg (show 0 ≤ center q-m-Real.sqrt (2*(height q-c)) by linarith) (show 0 ≤ center q-m+Real.sqrt (2*(height q-c)) by linarith)
      nlinarith
    · by_contra! h
      have hh := mul_nonneg (show 0 ≤ m-center q-Real.sqrt (2*(height q-c)) by linarith) (show 0 ≤ m-center q+Real.sqrt (2*(height q-c)) by linarith)
      nlinarith
  · rintro ⟨hlo,hhi⟩
    rw [gain_above q m (by linarith)]
    have hh := mul_pos (show 0 < m-center q+Real.sqrt (2*(height q-c)) by linarith)
      (show 0 < Real.sqrt (2*(height q-c))-(m-center q) by linarith)
    nlinarith

theorem perfect_signal_maximum :
    selectionGain 1 (1/2) = 1/8 := by norm_num [selectionGain]

open scoped BigOperators

def conditionalRow0 (p q t : ℝ) : Fin 4 → ℝ :=
  ![t, p-t, q-t, 1-p-q+t]

def conditionalRow1 (p q t : ℝ) : Fin 4 → ℝ :=
  ![1-p-q+t, q-t, p-t, t]

theorem row0_sum (p q t : ℝ) : ∑ i, conditionalRow0 p q t i = 1 := by
  simp [conditionalRow0, Fin.sum_univ_four]
  ring

theorem row1_sum (p q t : ℝ) : ∑ i, conditionalRow1 p q t i = 1 := by
  simp [conditionalRow1, Fin.sum_univ_four]

theorem row0_feasible (p q t : ℝ) :
    (∀ i, 0 ≤ conditionalRow0 p q t i) ↔
      0 ≤ t ∧ p+q-1 ≤ t ∧ t ≤ min p q := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [conditionalRow0] at h0 h1 h2 h3
    exact ⟨h0, by linarith, le_min (by linarith) (by linarith)⟩
  · rintro ⟨ht,hl,hu⟩ i
    have htp : t ≤ p := le_trans hu (min_le_left _ _)
    have htq : t ≤ q := le_trans hu (min_le_right _ _)
    fin_cases i <;> simp [conditionalRow0] <;> linarith

theorem row1_feasible (p q t : ℝ) :
    (∀ i, 0 ≤ conditionalRow1 p q t i) ↔
      0 ≤ t ∧ p+q-1 ≤ t ∧ t ≤ min p q := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [conditionalRow1] at h0 h1 h2 h3
    exact ⟨h3, by linarith, le_min (by linarith) (by linarith)⟩
  · rintro ⟨ht,hl,hu⟩ i
    have htp : t ≤ p := le_trans hu (min_le_left _ _)
    have htq : t ≤ q := le_trans hu (min_le_right _ _)
    fin_cases i <;> simp [conditionalRow1] <;> linarith

theorem row0_marginals (p q t : ℝ) :
    conditionalRow0 p q t 0 + conditionalRow0 p q t 1 = p ∧
    conditionalRow0 p q t 0 + conditionalRow0 p q t 2 = q := by
  simp [conditionalRow0]

theorem row1_marginals (p q t : ℝ) :
    conditionalRow1 p q t 2 + conditionalRow1 p q t 3 = p ∧
    conditionalRow1 p q t 1 + conditionalRow1 p q t 3 = q := by
  simp [conditionalRow1]

theorem feasible_under_symmetric_accuracies (p q t : ℝ) (hp : 1/2 ≤ p) (hq : 1/2 ≤ q) :
    (∀ i, 0 ≤ conditionalRow0 p q t i) ↔ p+q-1 ≤ t ∧ t ≤ min p q := by
  rw [row0_feasible]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by linarith [h.1], h⟩

def decoderAccuracy (p q t0 t1 : ℝ) (rule : Fin 4 → Bool) : ℝ :=
  (∑ i, if rule i then conditionalRow1 p q t1 i else conditionalRow0 p q t0 i)/2

def optimalRule (p q t0 t1 : ℝ) (i : Fin 4) : Bool :=
  decide (conditionalRow0 p q t0 i ≤ conditionalRow1 p q t1 i)

theorem accuracy_as_sum (p q t0 t1 : ℝ) :
    accuracy p q t0 t1 =
      (∑ i, max (conditionalRow0 p q t0 i) (conditionalRow1 p q t1 i))/2 := by
  simp [accuracy, conditionalRow0, conditionalRow1, Fin.sum_univ_four]

theorem decoder_bound (p q t0 t1 : ℝ) (rule : Fin 4 → Bool) :
    decoderAccuracy p q t0 t1 rule ≤ accuracy p q t0 t1 := by
  rw [decoderAccuracy, accuracy_as_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i hi
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem optimal_rule_achieves (p q t0 t1 : ℝ) :
    decoderAccuracy p q t0 t1 (optimalRule p q t0 t1) = accuracy p q t0 t1 := by
  rw [decoderAccuracy, accuracy_as_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : conditionalRow0 p q t0 i ≤ conditionalRow1 p q t1 i
  · simp [optimalRule, h]
  · have hh := le_of_lt (lt_of_not_ge h)
    simp [optimalRule, h, max_eq_left hh]

theorem joint_optimal_exact (p q t0 t1 : ℝ) (hp : 1/2 ≤ p) (hq : 1/2 ≤ q) :
    (∃ rule : Fin 4 → Bool,
       decoderAccuracy p q t0 t1 rule = accuracy p q t0 t1) ∧
      (∀ rule, decoderAccuracy p q t0 t1 rule ≤
        (1+max (p+q-1) |t0-t1|+max |p-q| |t0-t1|)/2) := by
  exact ⟨⟨optimalRule p q t0 t1, optimal_rule_achieves p q t0 t1⟩,
    fun rule => (symmetric_accuracy p q t0 t1 hp hq) ▸ decoder_bound p q t0 t1 rule⟩

theorem joint_cue_gain (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (1-m)*(accuracy (1-m/2) (1/2) (1/2) (1/2-m/2) - (1-m/2))
    = (1-m)*max 0 (m-1/2) := by
  rw [symmetric_accuracy _ _ _ _ (by linarith) (by norm_num)]
  rw [show (1-m/2)+(1/2)-1 = (1-m)/2 by ring,
    show (1-m/2)-(1/2) = (1-m)/2 by ring,
    show (1/2)-(1/2-m/2) = m/2 by ring,
    abs_of_nonneg (by linarith : 0 ≤ m/2),
    abs_of_nonneg (by linarith : 0 ≤ (1-m)/2)]
  by_cases h : m ≤ 1/2
  · rw [max_eq_left (by linarith : m/2 ≤ (1-m)/2), max_eq_left (by linarith : m-1/2 ≤ 0)]
    ring
  · rw [max_eq_right (by linarith [le_of_lt (lt_of_not_ge h)] : (1-m)/2 ≤ m/2),
      max_eq_right (by linarith [le_of_lt (lt_of_not_ge h)] : 0 ≤ m-1/2)]
    ring

theorem joint_cue_maximum (m : ℝ) :
    (1-m)*max 0 (m-1/2) ≤ 1/16 ∧
      (1-(3/4:ℝ))*max 0 (3/4-1/2) = 1/16 := by
  constructor
  · by_cases h : m ≤ 1/2
    · rw [max_eq_left (by linarith : m-1/2 ≤ 0)]; norm_num
    · rw [max_eq_right (by linarith [le_of_lt (lt_of_not_ge h)] : 0 ≤ m-1/2)]
      nlinarith [sq_nonneg (m-3/4)]
  · norm_num


end
end ViramelisIV

#print axioms ViramelisIV.max_eq_abs
#print axioms ViramelisIV.abs_pair_pos
#print axioms ViramelisIV.abs_pair
#print axioms ViramelisIV.accuracy_formula
#print axioms ViramelisIV.symmetric_accuracy
#print axioms ViramelisIV.accuracy_robust_iff
#print axioms ViramelisIV.gain_below
#print axioms ViramelisIV.gain_above
#print axioms ViramelisIV.gain_bound
#print axioms ViramelisIV.gain_maximum
#print axioms ViramelisIV.positive_selection_interval
#print axioms ViramelisIV.perfect_signal_maximum
#print axioms ViramelisIV.row0_sum
#print axioms ViramelisIV.row1_sum
#print axioms ViramelisIV.row0_feasible
#print axioms ViramelisIV.row1_feasible
#print axioms ViramelisIV.row0_marginals
#print axioms ViramelisIV.row1_marginals
#print axioms ViramelisIV.feasible_under_symmetric_accuracies
#print axioms ViramelisIV.accuracy_as_sum
#print axioms ViramelisIV.decoder_bound
#print axioms ViramelisIV.optimal_rule_achieves
#print axioms ViramelisIV.joint_optimal_exact
#print axioms ViramelisIV.joint_cue_gain
#print axioms ViramelisIV.joint_cue_maximum
