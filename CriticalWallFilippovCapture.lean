module
public import CriticalWallReference

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem critical_lower_high_filippov_captures_tangent (x m B : ℝ→ℝ) (a b r H c k η : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<r) (hr : r<b)
    (hab : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hk : 0<k ∧ k<1) (hη : 0<η) (hc : 0<c) (hd : 1/2-k*b=0) (hf : activeF b H c r=0)
    (hsol : interiorFilippovAfter a b c k η 0 x m B)
    (hstart : a<m 0 ∧ m 0<b ∧ stripPotential b r η a-stripPotential b r η r<activeEnergy b r k η (x 0) (m 0)) :
    ∃ T>0, m T=a ∧ k< x T ∧ ∃ R>T,m R=a ∧ x R=k ∧ ∀ t∈Icc T R,m t=a := by
  obtain ⟨y,n,hy,hn,hstate,hyd,hnd,hcy,hcn⟩ :=
    active_global_interior_exists b H c η k (x 0) (m 0) (hsol.2.2.1 0 le_rfl).1 (hsol.2.2.1 0 le_rfl).2
  obtain ⟨T,hT,hnT,hyT,hbefore⟩ := critical_lower_high_reference_wall y n a b r H c k η hb ha hr hk hη hd hf
    (by simpa only [hy,hn] using hstart) hstate hyd hnd hcy hcn
  have hmatch := active_segment_unique_from_interior x m B y n 0 T a b H c k η hT hab hH hsol hcy hcn
    ⟨hy.symm,hn.symm⟩ (fun t ht=>hstate t ht.1) hbefore
    (fun t ht=>(hyd t ht.1.le).hasDerivWithinAt) (fun t ht=>(hnd t ht.1.le).hasDerivWithinAt)
  have he := hmatch T ⟨hT.le,le_rfl⟩
  have hmT : m T=a := he.2.trans hnT
  have hxT : k<x T := by rw [he.1]; exact hyT
  have hab' : a<b := lt_trans ha.2 hr
  have hI : 0 < inactiveB k a := by
    unfold inactiveB
    nlinarith [mul_pos hk.1 (sub_pos.mpr hab')]
  have hka : (1/2-k*a)/(b-a)=k := by
    apply (div_eq_iff (sub_ne_zero.mpr hab'.ne')).mpr
    linarith
  have hsolT := interior_filippov_after_mono a b c k η 0 T x m B hsol hT.le
  obtain ⟨R,hR,hxR,hwall,_⟩ := filippov_wall_reaches_tangent x m B T a b k c η
    ⟨ha.1,by linarith [ha.2,hr,hb.2]⟩ hab' hη hc hI hsolT.1 hsolT.2.1 hmT
    (fun t ht=>hsolT.2.2.1 t ht) hsolT.2.2.2.1 hsolT.2.2.2.2.1 hsolT.2.2.2.2.2 (by rw [hka]; exact hxT)
  exact ⟨T,hT,hmT,hxT,R,hR,hwall R ⟨hR.le,le_rfl⟩,hxR.trans hka,hwall⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_lower_high_filippov_captures_tangent