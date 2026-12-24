module
public import ACWallToCycle

@[expose] public section


open Set Filter MeasureTheory
namespace ViramelisIV
noncomputable section

theorem ac_periodic_neighborhood_capture (a b H c k η P t0 : ℝ) (Y N C : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η) (hc : 0<c)
    (hI : 0 < inactiveB k a) (hper : slidingPeriodicSolution a b H c k η P Y N C)
    (hm0 : N t0=a) (hA : activeB b k (Y t0) a<0) :
    ∀ s,∃ r>0,∀ (x m B : ℝ→ℝ),interiorACFilippovAfter a b c k η s x m B →
      |x s-Y s|<r → |m s-N s|<r →
      ∃ T>s, m T=a ∧ x T=(1/2-k*a)/(b-a) ∧ ∀ t≥T,x (t+P)=x t ∧ m (t+P)=m t := by
  obtain ⟨R,hR,hcap⟩:=ac_near_strict_wall_to_cycle a b H c k η P (Y t0) Y N C ha hab hb hη hc hI hper hA
  intro s
  obtain ⟨j,hj⟩ := exists_nat_gt ((s-t0)/P)
  let v:=t0+(j:ℝ)*P
  have hsv : s<v := by
    have hh := (div_lt_iff₀ hper.1).mp hj
    unfold v
    linarith
  have hperN : ∀ j : ℕ,Y (t0+(j:ℝ)*P)=Y t0 ∧ N (t0+(j:ℝ)*P)=N t0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,show t0+((j:ℝ)+1)*P=(t0+(j:ℝ)*P)+P by ring]
      obtain ⟨h1,h2⟩:=hper.2.2.2.1 (t0+(j:ℝ)*P)
      exact ⟨h1.trans ih.1,h2.trans ih.2⟩
  have hvY : Y v=Y t0 := (hperN j).1
  have hvN : N v=a := (hperN j).2.trans hm0
  let E:=Real.exp (filippovStabilityConstant c k η*(v-s))
  have hE : 1≤E := Real.one_le_exp_iff.mpr (mul_nonneg (by unfold filippovStabilityConstant; positivity) (sub_nonneg.mpr hsv.le))
  have he : 0<E := by linarith
  let r:=R/(2*E)
  have hr : 0<r := div_pos hR (by positivity)
  have hEr : E*r=R/2 := by dsimp [r]; field_simp
  have hrR : r≤R/2 := by
    have hh := mul_le_mul_of_nonneg_right hE hr.le
    linarith
  refine ⟨r,hr,?_⟩
  intro x m B hsol hx hm
  have hx' : |Y s-x s|<r := by rwa [abs_sub_comm]
  have hm' : |N s-m s|<r := by rwa [abs_sub_comm]
  have hh := ac_filippov_continuous_dependence a b c k η s x m B Y N C ha.1.le hab hb hη hsol
    (ac_periodic_reference_is_ac a b H c k η P s Y N C ha.1 hb hη hper) v hsv.le
  have hsq : (Y s-x s)^2+(N s-m s)^2<2*r^2 := by
    have h1 := mul_pos (sub_pos.mpr hx') (add_pos_of_nonneg_of_pos (abs_nonneg (Y s-x s)) hr)
    have h2 := mul_pos (sub_pos.mpr hm') (add_pos_of_nonneg_of_pos (abs_nonneg (N s-m s)) hr)
    nlinarith only [h1,h2,sq_abs (Y s-x s),sq_abs (N s-m s)]
  have htot : (Y v-x v)^2+(N v-m v)^2<R^2 := by
    have h2 := mul_lt_mul_of_pos_left hsq he
    have h3 := mul_le_mul_of_nonneg_left hrR hR.le
    have h4 : E*(2*r^2)=R*r := by calc
      _=2*r*(E*r) := by ring
      _=R*r := by rw [hEr]; ring
    rw [h4] at h2
    change (Y v-x v)^2+(N v-m v)^2≤E*((Y s-x s)^2+(N s-m s)^2) at hh
    nlinarith only [hh,h2,h3,hR]
  have hxr : |x v-Y t0|<R := by
    rw [←hvY,abs_sub_comm]
    by_contra hn
    have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (show 0≤|Y v-x v|+R by positivity)
    nlinarith only [hp,htot,sq_abs (Y v-x v),sq_nonneg (N v-m v)]
  have hmr : |m v-a|<R := by
    rw [←hvN,abs_sub_comm]
    by_contra hn
    have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (show 0≤|N v-m v|+R by positivity)
    nlinarith only [hp,htot,sq_abs (N v-m v),sq_nonneg (Y v-x v)]
  obtain ⟨T,hT,hrest⟩:=hcap x m B v (ac_filippov_after_mono a b c k η s v x m B hsol hsv.le) hxr hmr
  exact ⟨T,lt_trans hsv hT,hrest⟩

theorem article_ac_attracting_cycle (q c η k : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingCriticalParameter q c η<k ∧ k<shootingK0 (center q)) :
    let a:=leftThreshold q
    let b:=center q
    ∃ (P : ℝ) (Y N C : ℝ→ℝ),slidingPeriodicSolution a b (height q) c k η P Y N C ∧
      ∀ s,∃ r>0,∀ (x m B : ℝ→ℝ),interiorACFilippovAfter a b c k η s x m B →
        |x s-Y s|<r → |m s-N s|<r →
        ∃ T>s, m T=a ∧ x T=(1/2-k*a)/(b-a) ∧ ∀ t≥T,x (t+P)=x t ∧ m (t+P)=m t := by
  dsimp only
  let a:=leftThreshold q
  let b:=center q
  let H:=height q
  obtain ⟨ha,ha1,hb,hb1,hab,hk0,hI⟩:=article_cycle_parameter_signs q c η k hq hq1 hc hH hη hk
  have ha' : 0<a ∧ a<1 := ⟨ha,ha1⟩
  have hb' : 0<b ∧ b<1 := ⟨hb,hb1⟩
  have hab2 : 2*b=1+a := by unfold a b center leftThreshold; ring
  have hH' : H=(1-b)^2/2 := by unfold H b center height; ring
  obtain ⟨U,y,n,hseg⟩ := article_returning_active_segment q c η k hq hq1 hc hH hη hk
  obtain ⟨P,Y,N,C,hper⟩ := article_sliding_cycle_exists q c η k hq hq1 hc hH hη hk
  have hsol0 : interiorFilippovAfter a b c k η 0 Y N C := by
    refine ⟨hper.2.1,hper.2.2.1,?_,fun t _=>hper.2.2.2.2.2.1 t,fun t _=>hper.2.2.2.2.2.2.1 t,fun t _=>hper.2.2.2.2.2.2.2.1 t⟩
    intro t _
    obtain ⟨h1,h2,h3,h4⟩:=hper.2.2.2.2.1 t
    exact ⟨⟨h1,h2⟩,lt_of_lt_of_le ha h3,lt_trans h4 hb1⟩
  have hzero := hper.2.2.2.2.2.2.2.2.1
  have hY0 : Y 0=(1/2-k*a)/(b-a) := hzero.2.trans (shootingF_at_tangent a b k hb hab)
  have hN0 : N 0=a := hzero.1
  have hrestart := segment_period_restart a b H c k η U 0 y n Y N C ha' hab hab2 hH' hη hc hk0 hI hseg hsol0 hN0 hY0
  have hmatch := hrestart.2.2.2.1 U (by simpa only [zero_add] using (show U∈Icc 0 U from ⟨hseg.1.le,le_rfl⟩))
  simp only [sub_zero] at hmatch
  have hm0 : N U=a := hmatch.2.trans hseg.2.2.2.2.1.1
  have hA : activeB b k (Y U) a<0 := by
    have hh := (div_lt_iff₀ (sub_pos.mpr hab)).mp hseg.2.2.2.2.1.2
    rw [hmatch.1]
    unfold activeB
    linarith
  exact ⟨P,Y,N,C,hper,ac_periodic_neighborhood_capture a b H c k η P U Y N C ha' hab hb' hη hc hI hper hm0 hA⟩

end
end ViramelisIV
#print axioms ViramelisIV.ac_periodic_neighborhood_capture
#print axioms ViramelisIV.article_ac_attracting_cycle
