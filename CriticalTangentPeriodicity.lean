module
public import CriticalTangentSegment

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem critical_tangent_restart (a b H c k η U s : ℝ) (y n x m B : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hk : 0<k) (hd : 1/2-k*b=0) (hη : 0<η) (hc : 0<c)
    (hseg : criticalTangentSegment a b H c k η U y n)
    (hsol : interiorFilippovAfter a b c k η s x m B)
    (hstart : x s=k ∧ m s=a) :
    (x (s+U)=k ∧ m (s+U)=a) ∧ ∀ t∈Icc s (s+U),x t=y (t-s) ∧ m t=n (t-s) := by
  obtain ⟨hU,hcy,hcn,hyn,hret,hstate',hactive,hyd,hnd⟩:=hseg
  obtain ⟨hcx,hcm,hstate,hxd,hmd,hB⟩:=hsol
  have hI : 0 < inactiveB k a := by
    unfold inactiveB
    nlinarith [mul_pos hk (sub_pos.mpr hab)]
  have he : (1/2-k*a)/(b-a)=k := by
    apply (div_eq_iff (sub_ne_zero.mpr hab.ne')).mpr
    linarith
  let ys:=fun t=>y (t-s)
  let ns:=fun t=>n (t-s)
  have hyc : Continuous ys := hcy.comp (by fun_prop)
  have hnc : Continuous ns := hcn.comp (by fun_prop)
  have hsy : x s=ys s ∧ m s=ns s := by simp [ys,ns,hstart.1,hstart.2,hyn.1,hyn.2]
  have hgood (t : ℝ) (ht : t∈Icc s (s+U)) : t-s∈Icc (0:ℝ) U := ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  have hmatch := active_segment_unique_from_tangent x m B ys ns s (s+U) a b H c k η (by linarith) ha hab hab2 hH hη hc hk.le hI
    hcx hcm hyc hnc hstart.2 (hstart.1.trans he.symm) hsy hstate hxd hmd hB
    (fun t ht=>hstate' (t-s) (hgood t ht))
    (fun t ht=>hactive (t-s) ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩)
    (fun t ht=>by
      have hh := (hyd (t-s) (hgood t ⟨ht.1.le,ht.2.le⟩)).comp t ((hasDerivAt_id t).sub_const s)
      convert hh.hasDerivWithinAt (s:=Ioi t) using 1
      · rfl
      · simp [ys,ns])
    (fun t ht=>by
      have hh := (hnd (t-s) (hgood t ⟨ht.1.le,ht.2.le⟩)).comp t ((hasDerivAt_id t).sub_const s)
      convert hh.hasDerivWithinAt (s:=Ioi t) using 1
      · rfl
      · simp [ys,ns])
  have hU' := hmatch (s+U) ⟨by linarith,le_rfl⟩
  have harg : s+U-s=U := by ring
  dsimp [ys,ns] at hU'
  rw [harg] at hU'
  exact ⟨⟨hU'.1.trans hret.1,hU'.2.trans hret.2⟩,hmatch⟩

theorem critical_tangent_all_returns (a b H c k η U s : ℝ) (y n x m B : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hk : 0<k) (hd : 1/2-k*b=0) (hη : 0<η) (hc : 0<c)
    (hseg : criticalTangentSegment a b H c k η U y n)
    (hsol : interiorFilippovAfter a b c k η s x m B)
    (hstart : x s=k ∧ m s=a) :
    ∀ j : ℕ, x (s+j*U)=k ∧ m (s+j*U)=a := by
  intro j
  induction j with
  | zero=> simpa using hstart
  | succ j ih =>
    let r:=s+(j:ℝ)*U
    have hrs : s≤r := by unfold r; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hseg.1.le)
    have hsol' := interior_filippov_after_mono a b c k η s r x m B hsol hrs
    have hret := critical_tangent_restart a b H c k η U r y n x m B ha hab hab2 hH hk hd hη hc hseg hsol' ih
    have hr : r+U=s+(↑(j+1):ℝ)*U := by unfold r; push_cast; ring
    change x (s+(↑(j+1):ℝ)*U)=k ∧ m (s+(↑(j+1):ℝ)*U)=a
    rw [←hr]
    exact hret.1

theorem critical_tangent_all_paths_match (a b H c k η U s r : ℝ) (y n x m B x' m' B' : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hk : 0<k) (hd : 1/2-k*b=0) (hη : 0<η) (hc : 0<c)
    (hseg : criticalTangentSegment a b H c k η U y n)
    (hsol : interiorFilippovAfter a b c k η s x m B)
    (hsol' : interiorFilippovAfter a b c k η r x' m' B')
    (hstart : x s=k ∧ m s=a) (hstart' : x' r=k ∧ m' r=a) :
    ∀ t≥0,x (s+t)=x' (r+t) ∧ m (s+t)=m' (r+t) := by
  have hU := hseg.1
  have hret := critical_tangent_all_returns a b H c k η U s y n x m B ha hab hab2 hH hk hd hη hc hseg hsol hstart
  have hret' := critical_tangent_all_returns a b H c k η U r y n x' m' B' ha hab hab2 hH hk hd hη hc hseg hsol' hstart'
  have hind : ∀ j : ℕ,∀ t∈Icc (0:ℝ) (j*U),x (s+t)=x' (r+t) ∧ m (s+t)=m' (r+t) := by
    intro j
    induction j with
    | zero =>
      intro t ht
      have hzero : t=0 := by simp only [Nat.cast_zero,zero_mul] at ht; exact le_antisymm ht.2 ht.1
      subst t
      simpa using And.intro (hstart.1.trans hstart'.1.symm) (hstart.2.trans hstart'.2.symm)
    | succ j ih =>
      intro t ht
      by_cases h : t≤j*U
      · exact ih t ⟨ht.1,h⟩
      · let u:=s+(j:ℝ)*U
        let v:=r+(j:ℝ)*U
        have hus : s≤u := by unfold u; exact le_add_of_nonneg_right (by positivity)
        have hvr : r≤v := by unfold v; exact le_add_of_nonneg_right (by positivity)
        have hsolu := interior_filippov_after_mono a b c k η s u x m B hsol hus
        have hsolv := interior_filippov_after_mono a b c k η r v x' m' B' hsol' hvr
        have ht' : t-j*U∈Icc (0:ℝ) U := by
          refine ⟨sub_nonneg.mpr (le_of_not_ge h),?_⟩
          push_cast at ht
          linarith [ht.2]
        have h1 := (critical_tangent_restart a b H c k η U u y n x m B ha hab hab2 hH hk hd hη hc hseg hsolu (hret j)).2
          (s+t) ⟨by unfold u; linarith [ht'.1],by unfold u; linarith [ht'.2]⟩
        have h2 := (critical_tangent_restart a b H c k η U v y n x' m' B' ha hab hab2 hH hk hd hη hc hseg hsolv (hret' j)).2
          (r+t) ⟨by unfold v; linarith [ht'.1],by unfold v; linarith [ht'.2]⟩
        have he : s+t-u=t-j*U := by unfold u; ring
        have he' : r+t-v=t-j*U := by unfold v; ring
        rw [he] at h1
        rw [he'] at h2
        exact ⟨h1.1.trans h2.1.symm,h1.2.trans h2.2.symm⟩
  intro t ht
  obtain ⟨j,hj⟩ := exists_nat_gt (t/U)
  exact hind j t ⟨ht,((div_lt_iff₀ hU).mp hj).le⟩

theorem critical_tangent_path_periodic (a b H c k η U s : ℝ) (y n x m B : ℝ→ℝ)
    (ha : 0<a ∧ a<1) (hab : a<b) (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hk : 0<k) (hd : 1/2-k*b=0) (hη : 0<η) (hc : 0<c)
    (hseg : criticalTangentSegment a b H c k η U y n)
    (hsol : interiorFilippovAfter a b c k η s x m B)
    (hstart : x s=k ∧ m s=a) :
    ∀ t≥s,x (t+U)=x t ∧ m (t+U)=m t := by
  have hret := (critical_tangent_restart a b H c k η U s y n x m B ha hab hab2 hH hk hd hη hc hseg hsol hstart).1
  have hsol' := interior_filippov_after_mono a b c k η s (s+U) x m B hsol (le_add_of_nonneg_right hseg.1.le)
  intro t ht
  have hh := critical_tangent_all_paths_match a b H c k η U (s+U) s y n x m B x m B ha hab hab2 hH hk hd hη hc
    hseg hsol' hsol hret hstart (t-s) (sub_nonneg.mpr ht)
  have h1 : s+U+(t-s)=t+U := by ring
  have h2 : s+(t-s)=t := by ring
  rwa [h1,h2] at hh

theorem critical_lower_high_filippov_eventual_periodic (x m B : ℝ→ℝ) (a b r H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<r) (hr : r<b)
    (hab : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hc : 0<c) (hd : 1/2-k*b=0) (hf : activeF b H c r=0)
    (hsol : interiorFilippovAfter a b c k η 0 x m B)
    (hstart : a<m 0 ∧ m 0<b ∧ stripPotential b r η a-stripPotential b r η r<activeEnergy b r k η (x 0) (m 0)) :
    ∃ T>0,∃ U>0, m T=a ∧ x T=k ∧ ∀ t≥T,x (t+U)=x t ∧ m (t+U)=m t := by
  obtain ⟨T,hT,hmT,hxT,R,hR,hmR,hxR,_⟩ := critical_lower_high_filippov_captures_tangent x m B a b r H c k η
    hb ha hr hab hH hk hη hc hd hf hsol hstart
  obtain ⟨U,y,n,hseg⟩ := critical_tangent_segment_exists a b r H c k η hb ha hr hk hη hd hf
  have hsolR := interior_filippov_after_mono a b c k η 0 R x m B hsol (lt_trans hT hR).le
  exact ⟨R,lt_trans hT hR,U,hseg.1,hmR,hxR,
    critical_tangent_path_periodic a b H c k η U R y n x m B ⟨ha.1,by linarith [ha.2,hr,hb.2]⟩
      (lt_trans ha.2 hr) hab hH hk.1 hd hη hc hseg hsolR ⟨hxR,hmR⟩⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_tangent_restart
#print axioms ViramelisIV.critical_tangent_all_returns
#print axioms ViramelisIV.critical_tangent_all_paths_match
#print axioms ViramelisIV.critical_tangent_path_periodic
#print axioms ViramelisIV.critical_lower_high_filippov_eventual_periodic