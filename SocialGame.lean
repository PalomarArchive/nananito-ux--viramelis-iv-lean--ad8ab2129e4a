module
public import DecisionFinite

@[expose] public section


namespace ViramelisIV
noncomputable section

def disagreeRow (h : ℝ) : Fin 4 → ℝ :=
  ![(1-h)/2, h/2, h/2, (1-h)/2]

theorem disagree_row0 (h : ℝ) :
    conditionalRow0 (1/2) (1/2) ((1-h)/2) = disagreeRow h := by
  funext i
  fin_cases i <;> simp [conditionalRow0,disagreeRow] <;> ring

theorem disagree_row1 (h : ℝ) :
    conditionalRow1 (1/2) (1/2) ((1-h)/2) = disagreeRow h := by
  funext i
  fin_cases i <;> simp [conditionalRow1,disagreeRow] <;> ring

def restrictedDisagreeAccuracy (h0 h1 : ℝ) : ℝ :=
  ((1-h0)/2+(1-h1)/2+max h0 h1)/2

theorem restricted_disagreement_formula (h0 h1 : ℝ) :
    restrictedDisagreeAccuracy h0 h1 = 1/2+|h1-h0|/4 := by
  unfold restrictedDisagreeAccuracy
  rw [max_eq_abs h0 h1, abs_sub_comm h0 h1]
  ring

theorem unrestricted_disagreement_formula (h0 h1 : ℝ) :
    accuracy (1/2) (1/2) ((1-h0)/2) ((1-h1)/2) = 1/2+|h1-h0|/2 := by
  rw [symmetric_accuracy _ _ _ _ (by norm_num) (by norm_num)]
  rw [show (1-(h0:ℝ))/2-(1-h1)/2=(h1-h0)/2 by ring, abs_div]
  norm_num
  rw [max_eq_right (div_nonneg (abs_nonneg (h1-h0)) (by norm_num : (0:ℝ) ≤ 2))]
  ring

theorem restricted_invasion (h0 h1 cs : ℝ) :
    0 < restrictedDisagreeAccuracy h0 h1 - 1/2 - cs ↔ cs < |h1-h0|/4 := by
  rw [restricted_disagreement_formula]
  constructor <;> intro h <;> linarith

def bundledPayoff (γ cx cy ρ z : ℝ) : ℝ :=
  2*γ*(ρ+(1-ρ)*z)-cx-cy

theorem bundled_zero_frequency (γ cx cy ρ : ℝ) :
    0 < bundledPayoff γ cx cy ρ 0 ↔ cx+cy < 2*γ*ρ := by
  unfold bundledPayoff
  constructor <;> intro h <;> nlinarith

theorem symmetric_assortment (ρ : ℝ) :
    0 < bundledPayoff (1/4) (1/8) (1/8) ρ 0 ↔ 1/2 < ρ := by
  rw [bundled_zero_frequency]
  constructor <;> intro h <;> linarith

def loss (p eps : ℝ) (d r : ℕ) : ℝ :=
  if d=0 then 0 else if d ≤ r then eps else p

def senderPayoff (p eps α : ℝ) (d r : ℕ) : ℝ :=
  loss p eps d r-α*d

def listenerPayoff (p eps β : ℝ) (d r : ℕ) : ℝ :=
  1-loss p eps d r-β*r

theorem honest_listener (p eps β : ℝ) (hβ : 0 < β) (r : ℕ) (hr : 0 < r) :
    listenerPayoff p eps β 0 r < listenerPayoff p eps β 0 0 := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  simp [listenerPayoff, loss]
  nlinarith [mul_pos hβ hr']

theorem listener_best (p eps β : ℝ) (hβ : 0 < β) (d r : ℕ)
    (hd : 0 < d) (hrd : r ≠ d) (hcost : β*d < p-eps) :
    listenerPayoff p eps β d r < listenerPayoff p eps β d d := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  rcases lt_or_gt_of_ne hrd with h | h
  · have hnot : ¬ d ≤ r := not_le_of_gt h
    have hr : 0 ≤ (r:ℝ) := by positivity
    simp [listenerPayoff, loss, hd0, hnot]
    nlinarith [mul_nonneg hβ.le hr]
  · have hle : d ≤ r := h.le
    have hcast : (d:ℝ)<(r:ℝ) := by exact_mod_cast h
    have hpos : 0 < (r:ℝ)-(d:ℝ) := by linarith
    simp [listenerPayoff, loss, hd0, hle]
    nlinarith [mul_pos hβ hpos]

theorem sender_first (p eps α : ℝ) (hα : 0 < α) (hpay : α < p)
    (d : ℕ) (hd : d ≠ 1) :
    senderPayoff p eps α d 0 < senderPayoff p eps α 1 0 := by
  by_cases h0 : d=0
  · subst d
    simp [senderPayoff,loss]
    linarith
  · have hd1 : 1 < d := by omega
    have hdcast : (1:ℝ)<(d:ℝ) := by exact_mod_cast hd1
    have hdpos : 0 < (d:ℝ)-1 := by linarith
    have hnot : ¬ d ≤ 0 := by omega
    simp [senderPayoff,loss,h0,hnot]
    nlinarith [mul_pos hα hdpos]

theorem sender_step (p eps α : ℝ) (hα : 0 < α) (he : α < eps)
    (r d : ℕ) (hr : 1 ≤ r) (hd : d ≠ r+1)
    (hcost : α*r < p-eps) :
    senderPayoff p eps α d r < senderPayoff p eps α (r+1) r := by
  have hnot : ¬ r+1 ≤ r := by omega
  have hp : α < p := by
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [mul_nonneg hα.le (show 0 ≤ (r:ℝ)-1 by linarith)]
  by_cases hd0 : d=0
  · subst d
    simp [senderPayoff,loss,hnot]
    nlinarith
  · by_cases hdetect : d ≤ r
    · have hd1 : 1 ≤ d := by omega
      have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd1
      simp [senderPayoff,loss,hd0,hdetect,hnot,Nat.cast_add]
      nlinarith [mul_nonneg hα.le (show 0 ≤ (d:ℝ)-1 by linarith)]
    · have hd2 : r+1 < d := by omega
      have hd' : (r:ℝ)+1 < d := by exact_mod_cast hd2
      simp [senderPayoff,loss,hd0,hdetect,hnot,Nat.cast_add]
      nlinarith [mul_pos hα (show 0 < (d:ℝ)-(r:ℝ)-1 by linarith)]

theorem sender_final (p eps α : ℝ) (hα : 0 < α) (he : α < eps)
    (r d : ℕ) (hr : 1 ≤ r) (hd : d ≠ 1) (hle : d ≤ r) :
    senderPayoff p eps α d r < senderPayoff p eps α 1 r := by
  by_cases hd0 : d=0
  · subst d
    simp [senderPayoff,loss,hr]
    linarith
  · have hd2 : 1 < d := by omega
    have hdcast : (1:ℝ)<(d:ℝ) := by exact_mod_cast hd2
    have hd' : 0 < (d:ℝ)-1 := by linarith
    simp [senderPayoff,loss,hd0,hle,hr]
    nlinarith [mul_pos hα hd']

end
end ViramelisIV

#print axioms ViramelisIV.disagree_row0
#print axioms ViramelisIV.disagree_row1
#print axioms ViramelisIV.restricted_disagreement_formula
#print axioms ViramelisIV.unrestricted_disagreement_formula
#print axioms ViramelisIV.restricted_invasion
#print axioms ViramelisIV.bundled_zero_frequency
#print axioms ViramelisIV.symmetric_assortment
#print axioms ViramelisIV.honest_listener
#print axioms ViramelisIV.listener_best
#print axioms ViramelisIV.sender_first
#print axioms ViramelisIV.sender_step
#print axioms ViramelisIV.sender_final
