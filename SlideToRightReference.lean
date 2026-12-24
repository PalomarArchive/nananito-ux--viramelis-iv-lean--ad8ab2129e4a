module
public import SlideToKnownCycle

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

set_option maxHeartbeats 600000
theorem slide_to_right_reference (a b c k η s xi : ℝ) (Y N C : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (_hb : 0<b ∧ b<1) (_hη : 0<η) (hc : 0<c)
    (hI : 0 < inactiveB k a) (hxi : 0<xi ∧ xi<1)
    (href : interiorFilippovAfter a b c k η 0 Y N C)
    (hY : Y 0=(1/2-k*a)/(b-a)) (hN : N 0=a)
    (hs : (1/2-k*a)/(b-a)<xi) :
    ∃ (T : ℝ) (x m B : ℝ→ℝ),s<T ∧ interiorFilippovAfter a b c k η s x m B ∧
      x s=xi ∧ m s=a ∧ m T=a ∧ x T=(1/2-k*a)/(b-a) ∧
      ∀ t≥T,x t=Y (t-T) ∧ m t=N (t-T) := by
  let z:=(1/2-k*a)/(b-a)
  have hz : 0<z := div_pos hI (sub_pos.mpr hab)
  obtain ⟨V,hV,hend,hslide,_⟩:=slide_path_reaches xi z c hz hs hxi.2 hc
  let T:=s+V
  let f:=fun t=>slidePath xi c (t-s)
  let x:=gluePhysical f Y T
  let m:=gluePhysical (fun _=>a) N T
  let B:=fun t=>if T≤t then C (t-T) else 0
  have hT : s<T := by unfold T; linarith
  have hY0 : Y 0=z := hY
  have hN0 : N 0=a := hN
  have hcs : Continuous (slidePath xi c) := continuous_iff_continuousAt.mpr fun t=>(slide_path_derivative xi c t hxi).continuousAt
  have hfc : Continuous f := hcs.comp (continuous_id.sub continuous_const)
  have hfx : Y 0=f T := by
    rw [hY0]
    unfold f T
    rw [show s+V-s=V by ring,hend]
  have hcx : Continuous x := glue_physical_continuous f Y T hfc href.1 hfx
  have hcm : Continuous m := glue_physical_continuous (fun _=>a) N T continuous_const href.2.1 hN0
  have hst:∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1) := by
    intro t ht
    rcases le_or_gt T t with h|h
    · have hh:=href.2.2.1 (t-T) (sub_nonneg.mpr h)
      simp only [x,m,gluePhysical,ite_eq_left h]
      exact hh
    · simp only [x,m,f,gluePhysical,ite_eq_right (not_le_of_gt h)]
      exact ⟨slide_path_state xi c (t-s) hxi,ha⟩
  have hxd : ∀ t≥s,HasDerivWithinAt x (X (x t)*fullF a c (m t)) (Ioi t) t := by
    intro t ht
    rcases le_or_gt T t with h|h
    · simp only [x,m,gluePhysical,ite_eq_left h]
      exact glue_shift_right_derivative f Y T t _ h (href.2.2.2.1 (t-T) (sub_nonneg.mpr h))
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
      exact glue_shift_right_derivative (fun _=>a) N T t _ h (href.2.2.2.2.1 (t-T) (sub_nonneg.mpr h))
    · simp only [m,B,gluePhysical,ite_eq_right (not_le_of_gt h),mul_zero]
      exact glue_physical_left_right_derivative (fun _=>a) N T t 0 h (hasDerivAt_const t a)
  have hB : ∀ t≥s,fullFilippovNormal a b k (x t) (m t) (B t) := by
    intro t ht
    rcases le_or_gt T t with h|h
    · simp only [x,m,B,gluePhysical,ite_eq_left h]
      exact href.2.2.2.2.2 (t-T) (sub_nonneg.mpr h)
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
    simp only [x,m,gluePhysical,ite_eq_left ht,and_self]

end
end ViramelisIV
#print axioms ViramelisIV.slide_to_right_reference
