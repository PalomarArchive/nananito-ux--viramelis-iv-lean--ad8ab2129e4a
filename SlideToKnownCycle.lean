module
public import ACWallCapture
public import ShootingAboveCycle

@[expose] public section


open Set Filter MeasureTheory
open scoped Topology
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 800000

theorem shift_right_derivative (f : ℝ→ℝ) (s t d : ℝ)
    (hd : HasDerivWithinAt f d (Ioi (t-s)) (t-s)) :
    HasDerivWithinAt (fun u=>f (u-s)) d (Ioi t) t := by
  have hi : HasDerivWithinAt (fun u:ℝ=>u-s) 1 (Ioi t) t := ((hasDerivAt_id t).sub_const s).hasDerivWithinAt
  have hh : MapsTo (fun u : ℝ=>u-s) (Ioi t) (Ioi (t-s)) := fun u hu=>sub_lt_sub_right hu s
  have hh' : HasDerivWithinAt (f ∘ fun u:ℝ=>u-s) (d*1) (Ioi t) t := hd.comp t hi hh
  rw [mul_one] at hh'
  exact hh'

theorem glue_shift_right_derivative (f g : ℝ→ℝ) (U t v : ℝ)
    (ht : U≤t) (hd : HasDerivWithinAt g v (Ioi (t-U)) (t-U)) :
    HasDerivWithinAt (gluePhysical f g U) v (Ioi t) t := by
  have hh := shift_right_derivative g U t v hd
  have he : (gluePhysical f g U)=ᶠ[𝓝[>] t] (fun u=>g (u-U)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact ite_eq_left (le_trans ht (le_of_lt hu))
  exact hh.congr_of_eventuallyEq he (by simp only [gluePhysical,ite_eq_left ht])

theorem slide_to_known_cycle (a b c k η P s xi : ℝ) (Y N C : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hb : 0<b ∧ b<1) (_hη : 0<η) (hc : 0<c)
    (hI : 0 < inactiveB k a) (hxi : 0<xi ∧ xi<1)
    (hper : slidingPeriodicSolution a b 0 c k η P Y N C)
    (hs : (1/2-k*a)/(b-a)<xi) :
    ∃ (T : ℝ) (x m B : ℝ→ℝ),s<T ∧ interiorFilippovAfter a b c k η s x m B ∧
      x s=xi ∧ m s=a ∧ m T=a ∧ x T=(1/2-k*a)/(b-a) ∧
      ∀ t≥T,x (t+P)=x t ∧ m (t+P)=m t := by
  let z:=(1/2-k*a)/(b-a)
  have hz : 0<z := div_pos hI (sub_pos.mpr hab)
  obtain ⟨V,hV,hend,hslide,_⟩:=slide_path_reaches xi z c hz hs hxi.2 hc
  let T:=s+V
  let f:=fun t=>slidePath xi c (t-s)
  let x:=gluePhysical f Y T
  let m:=gluePhysical (fun _=>a) N T
  let B:=fun t=>if T≤t then C (t-T) else 0
  have hT : s<T := by unfold T; linarith
  have hY0 : Y 0=z := hper.2.2.2.2.2.2.2.2.1.2.trans (shootingF_at_tangent a b k hb.1 hab)
  have hN0 : N 0=a := hper.2.2.2.2.2.2.2.2.1.1
  have hcs : Continuous (slidePath xi c) := continuous_iff_continuousAt.mpr fun t=>(slide_path_derivative xi c t hxi).continuousAt
  have hfc : Continuous f := hcs.comp (continuous_id.sub continuous_const)
  have hfx : Y 0=f T := by
    rw [hY0]
    unfold f T
    rw [show s+V-s=V by ring,hend]
  have hcx : Continuous x := glue_physical_continuous f Y T hfc hper.2.1 hfx
  have hcm : Continuous m := glue_physical_continuous (fun _=>a) N T continuous_const hper.2.2.1 hN0
  have hst:∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1) := by
    intro t ht
    rcases le_or_gt T t with h|h
    · obtain ⟨hy1,hy2,hn1,hn2⟩:=hper.2.2.2.2.1 (t-T)
      simp only [x,m,gluePhysical,ite_eq_left h]
      exact ⟨⟨hy1,hy2⟩,lt_of_lt_of_le ha.1 hn1,lt_trans hn2 hb.2⟩
    · simp only [x,m,f,gluePhysical,ite_eq_right (not_le_of_gt h)]
      exact ⟨slide_path_state xi c (t-s) hxi,ha⟩
  have hxd : ∀ t≥s,HasDerivWithinAt x (X (x t)*fullF a c (m t)) (Ioi t) t := by
    intro t ht
    rcases le_or_gt T t with h|h
    · simp only [x,m,gluePhysical,ite_eq_left h]
      exact glue_shift_right_derivative f Y T t _ h (hper.2.2.2.2.2.1 (t-T))
    · have hdf : HasDerivAt f (X (f t)*(-c)) t := by
        have hi := (hasDerivAt_id t).sub_const s
        convert (slide_path_derivative xi c (t-s) hxi).comp t hi using 1
        · rfl
        · ring
      simp only [x,m,gluePhysical,ite_eq_right (not_le_of_gt h),fullF_inactive a c a le_rfl]
      exact glue_physical_left_right_derivative f Y T t _ h hdf
  have hmd : ∀ t≥s,HasDerivWithinAt m (η*M (m t)*B t) (Ioi t) t := by
    intro t ht
    rcases le_or_gt T t with h|h
    · simp only [m,B,gluePhysical,ite_eq_left h]
      exact glue_shift_right_derivative (fun _=>a) N T t _ h (hper.2.2.2.2.2.2.1 (t-T))
    · simp only [m,B,gluePhysical,ite_eq_right (not_le_of_gt h),mul_zero]
      exact glue_physical_left_right_derivative (fun _=>a) N T t 0 h (hasDerivAt_const t a)
  have hB : ∀ t≥s,fullFilippovNormal a b k (x t) (m t) (B t) := by
    intro t ht
    rcases le_or_gt T t with h|h
    · simp only [x,m,B,gluePhysical,ite_eq_left h]
      exact hper.2.2.2.2.2.2.2.1 (t-T)
    · have hτ : t-s∈Ico 0 V := ⟨sub_nonneg.mpr ht,by unfold T at h; linarith⟩
      have hh := hslide (t-s) hτ
      have hA : activeB b k (f t) a≤0 := by
        have h1 := mul_le_mul_of_nonneg_right hh.le (sub_nonneg.mpr hab.le)
        unfold z at h1
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')] at h1
        unfold activeB f
        linarith
      simp only [x,m,B,gluePhysical,ite_eq_right (not_le_of_gt h),fullFilippovNormal,lt_irrefl,false_implies,true_and]
      exact fun _=>⟨hA,hI.le⟩
  refine ⟨T,x,m,B,hT,⟨hcx,hcm,hst,hxd,hmd,hB⟩,?_,?_,?_,?_,?_⟩
  · simp only [x,f,gluePhysical,ite_eq_right (not_le_of_gt hT),sub_self,slide_path_initial xi c hxi]
  · simp only [m,gluePhysical,ite_eq_right (not_le_of_gt hT)]
  · simp only [m,gluePhysical,ite_eq_left le_rfl,sub_self,hN0]
  · simp only [x,gluePhysical,ite_eq_left le_rfl,sub_self,hY0,z]
  · intro t ht
    have htP : T≤t+P := le_trans ht (le_add_of_nonneg_right hper.1.le)
    simp only [x,m,gluePhysical,ite_eq_left ht,ite_eq_left htP]
    rw [show t+P-T=t-T+P by ring]
    exact hper.2.2.2.1 (t-T)

end
end ViramelisIV
#print axioms ViramelisIV.shift_right_derivative
#print axioms ViramelisIV.glue_shift_right_derivative
#print axioms ViramelisIV.slide_to_known_cycle
