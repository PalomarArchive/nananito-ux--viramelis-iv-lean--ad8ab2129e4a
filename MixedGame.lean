module
public import SocialGame

@[expose] public section


open scoped BigOperators
namespace ViramelisIV
noncomputable section

def probabilityVector {A : Type*} [Fintype A] (w : A → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1

def rowValue {A B : Type*} [Fintype B] (W : A → B → ℝ)
    (v : B → ℝ) (a : A) : ℝ := ∑ b, v b * W a b

def colValue {A B : Type*} [Fintype A] (W : A → B → ℝ)
    (u : A → ℝ) (b : B) : ℝ := ∑ a, u a * W a b

def gameValue {A B : Type*} [Fintype A] [Fintype B] (W : A → B → ℝ)
    (u : A → ℝ) (v : B → ℝ) : ℝ := ∑ a, u a * rowValue W v a

theorem game_value_columns {A B : Type*} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (u : A → ℝ) (v : B → ℝ) :
    gameValue W u v = ∑ b, v b * colValue W u b := by
  simp only [gameValue,rowValue,colValue,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem weighted_upper {A : Type*} [Fintype A]
    (w f : A → ℝ) (hw : probabilityVector w) (c : ℝ)
    (h : ∀ a, f a ≤ c) : ∑ a, w a * f a ≤ c := by
  calc
    _ ≤ ∑ a, w a * c := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (hw.1 a))
    _ = c := by rw [← Finset.sum_mul,hw.2,one_mul]

theorem weighted_lower {A : Type*} [Fintype A]
    (w f : A → ℝ) (hw : probabilityVector w) (c : ℝ)
    (h : ∀ a, c ≤ f a) : c ≤ ∑ a, w a * f a := by
  calc
    c = ∑ a, w a * c := by rw [← Finset.sum_mul,hw.2,one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (hw.1 a))

theorem weighted_upper_equality {A : Type*} [Fintype A]
    (w f : A → ℝ) (hw : probabilityVector w) (c : ℝ)
    (h : ∀ a, f a ≤ c) (he : ∑ a, w a * f a = c)
    (a : A) (ha : 0 < w a) : f a = c := by
  classical
  have hs : ∑ i, w i * (c-f i) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2,one_mul,he,sub_self]
  have hnon : ∀ i, 0 ≤ w i * (c-f i) :=
    fun i => mul_nonneg (hw.1 i) (sub_nonneg.mpr (h i))
  have hle : w a * (c-f a) ≤ 0 := by
    rw [← hs]
    exact Finset.single_le_sum (fun i _ => hnon i) (Finset.mem_univ a)
  have hz : w a * (c-f a) = 0 := le_antisymm hle (hnon a)
  rcases mul_eq_zero.mp hz with hwz | hf
  · linarith
  · linarith

theorem weighted_lower_equality {A : Type*} [Fintype A]
    (w f : A → ℝ) (hw : probabilityVector w) (c : ℝ)
    (h : ∀ a, c ≤ f a) (he : ∑ a, w a * f a = c)
    (a : A) (ha : 0 < w a) : f a = c := by
  have hh : ∑ i, w i * (-f i) = -c := by
    simp only [mul_neg,Finset.sum_neg_distrib,he]
  have hh2 := weighted_upper_equality w (fun i => -f i) hw (-c)
    (fun i => neg_le_neg (h i)) hh a ha
  linarith

def saddle {A B : Type*} [Fintype A] [Fintype B] (W : A → B → ℝ)
    (u : A → ℝ) (v : B → ℝ) : Prop :=
  probabilityVector u ∧ probabilityVector v ∧
  (∀ a, rowValue W v a ≤ gameValue W u v) ∧
  (∀ b, gameValue W u v ≤ colValue W u b)

theorem saddle_cross_values {A B : Type*} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (u u' : A → ℝ) (v v' : B → ℝ)
    (h : saddle W u v) (h' : saddle W u' v') :
    gameValue W u v = gameValue W u' v' ∧
    gameValue W u' v = gameValue W u v ∧
    gameValue W u v' = gameValue W u v := by
  have h1 : gameValue W u' v ≤ gameValue W u v :=
    weighted_upper u' (rowValue W v) h'.1 _ h.2.2.1
  have h2 : gameValue W u' v' ≤ gameValue W u' v := by
    rw [game_value_columns W u' v]
    exact weighted_lower v (colValue W u') h.2.1 _ h'.2.2.2
  have h3 : gameValue W u v' ≤ gameValue W u' v' :=
    weighted_upper u (rowValue W v') h.1 _ h'.2.2.1
  have h4 : gameValue W u v ≤ gameValue W u v' := by
    rw [game_value_columns W u v']
    exact weighted_lower v' (colValue W u) h'.2.1 _ h.2.2.2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem saddle_cross {A B : Type*} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (u u' : A → ℝ) (v v' : B → ℝ)
    (h : saddle W u v) (h' : saddle W u' v') :
    saddle W u v' ∧ saddle W u' v := by
  obtain ⟨he,h1,h2⟩ := saddle_cross_values W u u' v v' h h'
  exact ⟨⟨h.1,h'.2.1,by rw [h2,he]; exact h'.2.2.1,by rw [h2]; exact h.2.2.2⟩,
    ⟨h'.1,h.2.1,by rw [h1]; exact h.2.2.1,by rw [h1,he]; exact h'.2.2.2⟩⟩

theorem saddle_supported_rows {A B : Type*} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (u : A → ℝ) (v : B → ℝ)
    (h : saddle W u v) (a : A) (ha : 0 < u a) :
    rowValue W v a = gameValue W u v :=
  weighted_upper_equality u (rowValue W v) h.1 _ h.2.2.1 rfl a ha

theorem saddle_supported_cols {A B : Type*} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (u : A → ℝ) (v : B → ℝ)
    (h : saddle W u v) (b : B) (hb : 0 < v b) :
    colValue W u b = gameValue W u v :=
  weighted_lower_equality v (colValue W u) h.2.1 _ h.2.2.2
    (game_value_columns W u v).symm b hb

def escalationGame (p eps α β : ℝ) (d r : ℕ) : ℝ :=
  loss p eps d r - α*d + β*r

theorem sender_adjacent_game (p eps α β : ℝ) (d r : ℕ) (hd : 0 < d) :
    escalationGame p eps α β (d+1) r - escalationGame p eps α β d r =
      (if r=d then p-eps else 0)-α := by
  unfold escalationGame loss
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hd1 : d+1 ≠ 0 := by omega
  by_cases he : r=d
  · subst r
    simp [hd0]
    ring
  · by_cases hr : d ≤ r
    · have h : d+1 ≤ r := by omega
      simp [hd0,hr,h,he]
      ring
    · have h : ¬ d+1 ≤ r := by omega
      simp [hd0,hr,h,he]
      ring

theorem listener_adjacent_game (p eps α β : ℝ) (d r : ℕ) :
    escalationGame p eps α β d (r+1) - escalationGame p eps α β d r =
      β - (if d=r+1 then p-eps else 0) := by
  unfold escalationGame loss
  by_cases hd : d=0
  · subst d
    simp
    ring
  · by_cases he : d=r+1
    · subst d
      simp
      ring
    · by_cases hr : d ≤ r
      · have h : d ≤ r+1 := by omega
        simp [hd,he,hr,h]
        ring
      · have h : ¬ d ≤ r+1 := by omega
        simp [hd,he,hr,h]
        ring

theorem sender_adjacent_expected (n d : ℕ) (hd : 0 < d) (hdn : d < n)
    (p eps α β : ℝ) (v : Fin n → ℝ) (hv : probabilityVector v) :
    (∑ r, v r * escalationGame p eps α β (d+1) r.val) -
    (∑ r, v r * escalationGame p eps α β d r.val) =
    (p-eps)*v ⟨d,hdn⟩-α := by
  classical
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, sender_adjacent_game p eps α β d _ hd, mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hv.2,one_mul]
  congr 1
  calc
    _ = ∑ r : Fin n, if r = ⟨d,hdn⟩ then v r*(p-eps) else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      by_cases he : r.val = d
      · have h : r = ⟨d,hdn⟩ := Fin.ext he
        simp [h]
      · have h : r ≠ ⟨d,hdn⟩ := fun h => he (congrArg Fin.val h)
        simp [he,h]
    _ = _ := by simp [mul_comm]

theorem listener_adjacent_expected (n r : ℕ) (hrn : r+1 < n)
    (p eps α β : ℝ) (u : Fin n → ℝ) (hu : probabilityVector u) :
    (∑ d, u d * escalationGame p eps α β d.val (r+1)) -
    (∑ d, u d * escalationGame p eps α β d.val r) =
    β-(p-eps)*u ⟨r+1,hrn⟩ := by
  classical
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub,listener_adjacent_game,mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hu.2,one_mul]
  congr 1
  calc
    _ = ∑ d : Fin n, if d = ⟨r+1,hrn⟩ then u d*(p-eps) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases he : d.val = r+1
      · have h : d = ⟨r+1,hrn⟩ := Fin.ext he
        simp [h]
      · have h : d ≠ ⟨r+1,hrn⟩ := fun h => he (congrArg Fin.val h)
        simp [he,h]
    _ = _ := by simp [mul_comm]

end
end ViramelisIV
#print axioms ViramelisIV.game_value_columns
#print axioms ViramelisIV.weighted_upper
#print axioms ViramelisIV.weighted_lower
#print axioms ViramelisIV.weighted_upper_equality
#print axioms ViramelisIV.weighted_lower_equality
#print axioms ViramelisIV.saddle_cross_values
#print axioms ViramelisIV.saddle_cross
#print axioms ViramelisIV.saddle_supported_rows
#print axioms ViramelisIV.saddle_supported_cols
#print axioms ViramelisIV.sender_adjacent_game
#print axioms ViramelisIV.listener_adjacent_game
#print axioms ViramelisIV.sender_adjacent_expected
#print axioms ViramelisIV.listener_adjacent_expected
