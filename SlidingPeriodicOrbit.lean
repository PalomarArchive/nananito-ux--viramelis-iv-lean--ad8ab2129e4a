module
public import GluePhysical
public import PeriodicPhysicalContinuous
public import LowerHighCost
public import FiniteReturnPhysical

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def fullFilippovNormal (a b k x m B : ℝ) : Prop :=
  (m<a → B=inactiveB k m) ∧ (a<m → B=activeB b k x m) ∧
  (m=a → activeB b k x m ≤ B ∧ B ≤ inactiveB k m)

theorem slidingRealContinuousSMul : ContinuousSMul ℝ ℝ := inferInstance

def slidingPeriodicSolution (a b _H c k η P : ℝ) (x m B : ℝ→ℝ) : Prop :=
  0<P ∧ Continuous x ∧ Continuous m ∧
  (∀ t,x (t+P)=x t ∧ m (t+P)=m t) ∧
  (∀ t,0<x t ∧ x t<1 ∧ a≤m t ∧ m t<b) ∧
  (∀ t,@HasDerivWithinAt ℝ _ ℝ _ _ _ slidingRealContinuousSMul x (X (x t)*fullF a c (m t)) (Ioi t) t) ∧
  (∀ t,@HasDerivWithinAt ℝ _ ℝ _ _ _ slidingRealContinuousSMul m (η*M (m t)*B t) (Ioi t) t) ∧
  (∀ t,fullFilippovNormal a b k (x t) (m t) (B t)) ∧
  (m 0=a ∧ x 0=shootingF b k a) ∧
  (∃ t∈Ioo 0 P,a<m t) ∧ ∃ U∈Ioo 0 P,∀ t∈Icc U P,m t=a

theorem returning_segment_sliding_periodic (xp mp : ℝ→ℝ) (a b n H c k η U : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<n) (hn : n<b) (hab : 2*b=1+a)
    (hH : H=(1-b)^2/2) (hc : 0<c) (_hη : 0<η) (hk : k<1/(2*a))
    (hU : 0<U) (hcx : Continuous xp) (hcm : Continuous mp)
    (hstart : mp 0=a ∧ xp 0=shootingF b k a)
    (hreturn : mp U=a ∧ shootingF b k a<xp U)
    (hstate : ∀ t∈Icc 0 U,(0<xp t ∧ xp t<1) ∧ mp t∈Icc a n)
    (hmin : ∀ t∈Ioo 0 U,mp t∈Ioo a n)
    (hxd : ∀ t∈Icc 0 U,HasDerivAt xp (activeXVel b H c (xp t) (mp t)) t)
    (hmd : ∀ t∈Icc 0 U,HasDerivAt mp (activeMVel b η k (xp t) (mp t)) t) :
    ∃ (P : ℝ) (x m B : ℝ→ℝ),slidingPeriodicSolution a b H c k η P x m B ∧
      P=U+(logit (xp U)-logit (shootingF b k a))/c := by
  let s:=shootingF b k a
  let xi:=xp U
  have hs : 0<s := by unfold s; rw [←hstart.2]; exact (hstate 0 ⟨le_rfl,hU.le⟩).1.1
  have hxi : 0<xi ∧ xi<1 := (hstate U ⟨hU.le,le_rfl⟩).1
  have hsi : s<xi := hreturn.2
  obtain ⟨V,hV,hend,hslide,htime⟩ := slide_path_reaches xi s c hs hsi hxi.2 hc
  let P:=U+V
  have hP : 0<P := add_pos hU hV
  let f:=gluePhysical xp (slidePath xi c) U
  let g:=gluePhysical mp (fun _=>a) U
  have hslidec : Continuous (slidePath xi c) := continuous_iff_continuousAt.mpr fun t=>(slide_path_derivative xi c t hxi).continuousAt
  have hfc : Continuous f := glue_physical_continuous xp (slidePath xi c) U hcx hslidec (slide_path_initial xi c hxi)
  have hgc : Continuous g := glue_physical_continuous mp (fun _=>a) U hcm continuous_const hreturn.1.symm
  have hf0 : f 0=s := by unfold f gluePhysical s; rw [ite_eq_right (not_le_of_gt hU),hstart.2]
  have hg0 : g 0=a := by unfold g gluePhysical; rw [ite_eq_right (not_le_of_gt hU),hstart.1]
  have hfP : f P=s := by
    unfold f gluePhysical
    rw [ite_eq_left (show U≤P by unfold P; linarith),show P-U=V by unfold P; ring]
    exact hend
  have hgP : g P=a := by unfold g gluePhysical; exact ite_eq_left (show U≤P by unfold P; linarith)
  let x:=fun t=>f (periodPhase P t)
  let m:=fun t=>g (periodPhase P t)
  let B:=fun t=>if U≤periodPhase P t then 0 else activeB b k (x t) (m t)
  have hseg (t : ℝ) (ht : t∈Ico 0 P) :
      0<f t ∧ f t<1 ∧ a≤g t ∧ g t<b := by
    by_cases h : U≤t
    · have h1 := slide_path_state xi c (t-U) hxi
      simp only [f,g,gluePhysical,ite_eq_left h]
      exact ⟨h1.1,h1.2,le_rfl,lt_trans ha.2 hn⟩
    · have h1 := hstate t ⟨ht.1,(lt_of_not_ge h).le⟩
      simp only [f,g,gluePhysical,ite_eq_right h]
      exact ⟨h1.1.1,h1.1.2,h1.2.1,lt_of_le_of_lt h1.2.2 hn⟩
  have hXseg (t : ℝ) (ht : t∈Ico 0 P) :
      HasDerivWithinAt f (X (f t)*fullF a c (g t)) (Ioi t) t := by
    by_cases h : U≤t
    · have hd := glue_physical_right_derivative xp (slidePath xi c) U t _ h (slide_path_derivative xi c (t-U) hxi)
      simp only [f,g,gluePhysical,ite_eq_left h,fullF_inactive a c a le_rfl]
      exact hd
    · have htU : t<U := lt_of_not_ge h
      have hh := hstate t ⟨ht.1,htU.le⟩
      have hd := glue_physical_left_right_derivative xp (slidePath xi c) U t _ htU (hxd t ⟨ht.1,htU.le⟩)
      simp only [f,g,gluePhysical,ite_eq_right h,fullF_active a b H c _ hab hH hh.2.1]
      exact hd
  let Bseg:=fun t=>if U≤t then 0 else activeB b k (f t) (g t)
  have hMseg (t : ℝ) (ht : t∈Ico 0 P) :
      HasDerivWithinAt g (η*M (g t)*Bseg t) (Ioi t) t := by
    by_cases h : U≤t
    · have hd := glue_physical_right_derivative mp (fun _=>a) U t 0 h (hasDerivAt_const (t-U) a)
      simpa only [g,Bseg,gluePhysical,ite_eq_left h,mul_zero] using hd
    · have htU : t<U := lt_of_not_ge h
      have hd := glue_physical_left_right_derivative mp (fun _=>a) U t _ htU (hmd t ⟨ht.1,htU.le⟩)
      simp only [g,f,Bseg,gluePhysical,ite_eq_right h]
      exact hd
  have hBseg (t : ℝ) (ht : t∈Ico 0 P) : fullFilippovNormal a b k (f t) (g t) (Bseg t) := by
    by_cases h : U≤t
    · have hτ : t-U∈Ico 0 V := ⟨sub_nonneg.mpr h,by unfold P at ht; linarith [ht.2]⟩
      have hh := hslide (t-U) hτ
      have ha0 : 0<a := ha.1
      have hba : 0<b-a := by linarith [ha.2,hn]
      have h0 : inactiveB k a>0 := by
        unfold inactiveB
        have hK := (lt_div_iff₀ (show 0<2*a by positivity)).mp hk
        nlinarith
      have hse : s=(1/2-k*a)/(b-a) := shootingF_at_tangent a b k hb.1 (lt_trans ha.2 hn)
      have hAct : activeB b k (slidePath xi c (t-U)) a≤0 := by
        unfold activeB
        have h1 := mul_le_mul_of_nonneg_right hh.le hba.le
        rw [hse] at h1
        rw [div_mul_cancel₀ _ hba.ne'] at h1
        linarith
      simp only [fullFilippovNormal,g,f,Bseg,gluePhysical,ite_eq_left h,lt_irrefl,false_implies,true_and]
      exact fun _ => ⟨hAct,h0.le⟩
    · have hh:=hstate t ⟨ht.1,(lt_of_not_ge h).le⟩
      simp only [fullFilippovNormal,f,g,Bseg,gluePhysical,ite_eq_right h]
      refine ⟨fun hlt=>False.elim ((not_lt_of_ge hh.2.1) hlt),fun _=>True.intro,?_⟩
      intro hm
      refine ⟨le_rfl,?_⟩
      unfold activeB inactiveB
      rw [hm]
      nlinarith [mul_nonneg hh.1.1.le (show 0≤b-a by linarith [ha.2,hn])]
  refine ⟨P,x,m,B,?_,?_⟩
  · refine ⟨hP,periodic_extension_continuous f P hP hfc (hfP.trans hf0.symm),
      periodic_extension_continuous g P hP hgc (hgP.trans hg0.symm),?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t
      simp [x,m,period_phase_periodic P hP]
    · intro t
      exact hseg _ (period_phase_mem P t hP)
    · intro t
      exact periodic_extension_right_derivative f P hP t _ (hXseg _ (period_phase_mem P t hP))
    · intro t
      exact periodic_extension_right_derivative g P hP t _ (hMseg _ (period_phase_mem P t hP))
    · intro t
      exact hBseg _ (period_phase_mem P t hP)
    · have hz := period_phase_eq_self P 0 hP ⟨le_rfl,hP⟩
      exact ⟨by unfold m; rw [hz,hg0],by unfold x; rw [hz,hf0]⟩
    · let t:=U/2
      have ht : t∈Ioo 0 U := ⟨by unfold t; linarith,by unfold t; linarith⟩
      have htP : t∈Ioo 0 P := ⟨ht.1,by unfold P; linarith [ht.2]⟩
      refine ⟨t,htP,?_⟩
      unfold m
      rw [period_phase_eq_self P t hP ⟨htP.1.le,htP.2⟩]
      unfold g gluePhysical
      rw [ite_eq_right (not_le_of_gt ht.2)]
      exact (hmin t ht).1
    · refine ⟨U,⟨hU,by unfold P; linarith⟩,?_⟩
      intro t ht
      rcases eq_or_lt_of_le ht.2 with he|he
      · rw [he]
        unfold m
        have hp0 := period_phase_eq_self P 0 hP ⟨le_rfl,hP⟩
        have hp := period_phase_periodic P hP 0
        rw [zero_add,hp0] at hp
        rw [hp,hg0]
      · unfold m
        rw [period_phase_eq_self P t hP ⟨le_trans hU.le ht.1,he⟩]
        unfold g gluePhysical
        exact ite_eq_left ht.1
  · unfold P
    rw [htime]

end
end ViramelisIV
#print axioms ViramelisIV.returning_segment_sliding_periodic
