module
public import FilippovDependence
public import ShootingAboveCycle

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem article_cycle_tangent_capture (q c η k : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingCriticalParameter q c η<k ∧ k<shootingK0 (center q)) :
    let a:=leftThreshold q
    let b:=center q
    let z:=(1/2-k*a)/(b-a)
    ∃ (P r : ℝ),0<P ∧ 0<r ∧
      ∀ (x m B : ℝ→ℝ),interiorFilippovAfter a b c k η 0 x m B →
        |x 0-z|<r → |m 0-a|<r →
        ∃ T>0, m T=a ∧ x T=z ∧ ∀ t≥T,x (t+P)=x t ∧ m (t+P)=m t := by
  dsimp only
  let a:=leftThreshold q
  let b:=center q
  let H:=height q
  let z:=(1/2-k*a)/(b-a)
  obtain ⟨ha,ha1,hb,hb1,hab,hk0,hI⟩:=article_cycle_parameter_signs q c η k hq hq1 hc hH hη hk
  have ha' : 0<a ∧ a<1 := ⟨ha,ha1⟩
  have hb' : 0<b ∧ b<1 := ⟨hb,hb1⟩
  have hab2 : 2*b=1+a := by unfold a b center leftThreshold; ring
  have hH' : H=(1-b)^2/2 := by unfold H b center height; ring
  obtain ⟨U,y,n,hseg⟩ := article_returning_active_segment q c η k hq hq1 hc hH hη hk
  obtain ⟨P0,Y,N,C,hper⟩ := article_sliding_cycle_exists q c η k hq hq1 hc hH hη hk
  have hsol0 : interiorFilippovAfter a b c k η 0 Y N C := by
    refine ⟨hper.2.1,hper.2.2.1,?_,fun t _=>hper.2.2.2.2.2.1 t,fun t _=>hper.2.2.2.2.2.2.1 t,fun t _=>hper.2.2.2.2.2.2.2.1 t⟩
    intro t _
    obtain ⟨h1,h2,h3,h4⟩:=hper.2.2.2.2.1 t
    exact ⟨⟨h1,h2⟩,lt_of_lt_of_le ha h3,lt_trans h4 hb1⟩
  have hzero := hper.2.2.2.2.2.2.2.2.1
  have hY0 : Y 0=z := hzero.2.trans (shootingF_at_tangent a b k hb hab)
  have hN0 : N 0=a := hzero.1
  have hrestart := segment_period_restart a b H c k η U 0 y n Y N C ha' hab hab2 hH' hη hc hk0 hI hseg hsol0 hN0 hY0
  have hmatch := hrestart.2.2.2.1 U (by simpa only [zero_add] using (show U∈Icc 0 U from ⟨hseg.1.le,le_rfl⟩))
  simp only [sub_zero] at hmatch
  obtain ⟨R,hR,hcap⟩:=near_return_eventual_periodicity a b H c k η U y n ha' hb' hab hab2 hH' hη hc hk0 hI hseg
  let E:=Real.exp (filippovStabilityConstant c k η*U)
  have hE : 1≤E := Real.one_le_exp_iff.mpr (mul_nonneg (by unfold filippovStabilityConstant; positivity) hseg.1.le)
  have he : 0<E := by linarith
  let r:=R/(2*E)
  have hr : 0<r := div_pos hR (by positivity)
  have hEr : E*r=R/2 := by dsimp [r]; field_simp
  have hrR : r≤R/2 := by
    have hh := mul_le_mul_of_nonneg_right hE hr.le
    linarith
  refine ⟨segmentPeriod a b c k U y,r, hrestart.1,hr,?_⟩
  intro x m B hsol hx hm
  have hx' : |Y 0-x 0|<r := by rw [hY0,abs_sub_comm]; exact hx
  have hm' : |N 0-m 0|<r := by rw [hN0,abs_sub_comm]; exact hm
  have hh := filippov_path_continuous_dependence a b c k η 0 x m B Y N C ha.le hab hb' hη hsol hsol0 U hseg.1.le
  rw [sub_zero] at hh
  have hsq : (Y 0-x 0)^2+(N 0-m 0)^2<2*r^2 := by
    have h1 := mul_pos (sub_pos.mpr hx') (add_pos_of_nonneg_of_pos (abs_nonneg (Y 0-x 0)) hr)
    have h2 := mul_pos (sub_pos.mpr hm') (add_pos_of_nonneg_of_pos (abs_nonneg (N 0-m 0)) hr)
    nlinarith only [h1,h2,sq_abs (Y 0-x 0),sq_abs (N 0-m 0)]
  have htot : (Y U-x U)^2+(N U-m U)^2<R^2 := by
    have h2 := mul_lt_mul_of_pos_left hsq he
    have h3 := mul_le_mul_of_nonneg_left hrR hR.le
    have h4 : E*(2*r^2)=R*r := by calc
      _=2*r*(E*r) := by ring
      _=R*r := by rw [hEr]; ring
    rw [h4] at h2
    change (Y U-x U)^2+(N U-m U)^2≤E*((Y 0-x 0)^2+(N 0-m 0)^2) at hh
    nlinarith only [hh,h2,h3,hR]
  have hxr : |x U-y U|<R := by
    rw [←hmatch.1,abs_sub_comm]
    by_contra hn
    have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (show 0≤|Y U-x U|+R by positivity)
    nlinarith only [hp,htot,sq_abs (Y U-x U),sq_nonneg (N U-m U)]
  have hmr : |m U-a|<R := by
    have hna : n U=a := hseg.2.2.2.2.1.1
    rw [←hna,←hmatch.2,abs_sub_comm]
    by_contra hn
    have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (show 0≤|N U-m U|+R by positivity)
    nlinarith only [hp,htot,sq_abs (N U-m U),sq_nonneg (Y U-x U)]
  obtain ⟨T,hT,hrest⟩ := hcap x m B U (interior_filippov_after_mono a b c k η 0 U x m B hsol hseg.1.le) hxr hmr
  exact ⟨T,lt_trans hseg.1 hT,hrest⟩

end
end ViramelisIV
#print axioms ViramelisIV.article_cycle_tangent_capture
