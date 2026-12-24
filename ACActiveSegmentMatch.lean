module
public import ACFiniteDependence
public import ACLowerAttractingComplete

@[expose] public section


open Set Filter MeasureTheory
namespace ViramelisIV
noncomputable section

theorem bounded_derivative_absolutely_continuous (f v : ℝ→ℝ) (s T C : ℝ)
    (hT : s≤T) (hC : 0≤C) (hf : ContinuousOn f (Icc s T))
    (hd : ∀ t∈Icc s T,HasDerivAt f (v t) t)
    (hB : ∀ t∈Icc s T,|v t|≤C) :
    AbsolutelyContinuousOnInterval f s T := by
  let K : NNReal:=⟨C,hC⟩
  have hLip : LipschitzOnWith K f (Icc s T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rcases lt_trichotomy x y with h|h|h
    · have hxy : Icc x y⊆Icc s T:=Icc_subset_Icc hx.1 hy.2
      have hh := derivative_abs_endpoint f v x y C h (hf.mono hxy)
        (fun z hz=>hd z (hxy ⟨hz.1.le,hz.2.le⟩)) (fun z hz=>hB z (hxy ⟨hz.1.le,hz.2.le⟩))
      rw [dist_comm (f x),dist_comm x,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h.le)]
      exact hh
    · rw [h,dist_self,dist_self,mul_zero]
    · have hyx : Icc y x⊆Icc s T:=Icc_subset_Icc hy.1 hx.2
      have hh := derivative_abs_endpoint f v y x C h (hf.mono hyx)
        (fun z hz=>hd z (hyx ⟨hz.1.le,hz.2.le⟩)) (fun z hz=>hB z (hyx ⟨hz.1.le,hz.2.le⟩))
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h.le)]
      exact hh
  rw [←uIcc_of_le hT] at hLip
  exact hLip.absolutelyContinuousOnInterval

theorem ac_matches_active_segment (a b H c k η s T : ℝ) (x m B y n : ℝ→ℝ)
    (ha : 0<a) (hab : a<b) (hb : 0<b ∧ b<1) (hη : 0<η) (_hT : s≤T)
    (hab2 : 2*b=1+a) (hH : H=(1-b)^2/2)
    (hsol : interiorACFilippovAfter a b c k η s x m B)
    (hstate' : ∀ t∈Icc s T,(0<y t ∧ y t<1) ∧ (0<n t ∧ n t<1) ∧ a≤n t)
    (hcy : ContinuousOn y (Icc s T)) (hcn : ContinuousOn n (Icc s T))
    (hyd : ∀ t∈Icc s T,HasDerivAt y (activeXVel b H c (y t) (n t)) t)
    (hnd : ∀ t∈Icc s T,HasDerivAt n (activeMVel b η k (y t) (n t)) t)
    (hstart : x s=y s ∧ m s=n s) :
    ∀ t∈Icc s T,x t=y t ∧ m t=n t := by
  obtain ⟨Cx,hCx,hCxb⟩:=compact_square_bound (fun x m=>activeXVel b H c x m) (by unfold activeXVel activeF X; fun_prop)
  obtain ⟨Cm,hCm,hCmb⟩:=activeMVel_bound b η k
  intro t ht
  have hsub : Icc s t⊆Icc s T := Icc_subset_Icc_right ht.2
  obtain ⟨hxAc,hmAc,hd⟩:=hsol.2 t ht.1
  have hyAc := bounded_derivative_absolutely_continuous y (fun u=>activeXVel b H c (y u) (n u)) s t Cx ht.1 hCx
    (hcy.mono hsub) (fun u hu=>hyd u (hsub hu)) (fun u hu=>hCxb _ _ (hstate' u (hsub hu)).1.1.le (hstate' u (hsub hu)).1.2.le (hstate' u (hsub hu)).2.1.1.le (hstate' u (hsub hu)).2.1.2.le)
  have hnAc := bounded_derivative_absolutely_continuous n (fun u=>activeMVel b η k (y u) (n u)) s t Cm ht.1 hCm
    (hcn.mono hsub) (fun u hu=>hnd u (hsub hu)) (fun u hu=>hCmb _ _ (hstate' u (hsub hu)).1.1.le (hstate' u (hsub hu)).1.2.le (hstate' u (hsub hu)).2.1.1.le (hstate' u (hsub hu)).2.1.2.le)
  let C:=fun u=>activeB b k (y u) (n u)
  have hder' : ∀ᵐ u ∂volume,u∈Icc s t → HasDerivAt y (X (y u)*fullF a c (n u)) u ∧
      HasDerivAt n (η*M (n u)*C u) u ∧ fullFilippovNormal a b k (y u) (n u) (C u) := by
    apply Filter.Eventually.of_forall
    intro u hu
    have hh := hstate' u (hsub hu)
    refine ⟨?_,hnd u (hsub hu),?_⟩
    · rw [fullF_active a b H c (n u) hab2 hH hh.2.2]
      exact hyd u (hsub hu)
    · refine ⟨fun h=>False.elim ((not_lt_of_ge hh.2.2) h),fun _=>rfl,?_⟩
      intro h
      refine ⟨le_rfl,?_⟩
      unfold C activeB inactiveB
      rw [h]
      nlinarith [mul_nonneg hh.1.1.le (sub_nonneg.mpr hab.le)]
  have he := ac_filippov_finite_dependence a b c k η s t x m B y n C ha.le hab hb hη ht.1
    (fun u hu=>hsol.1 u hu.1) (fun u hu=>⟨(hstate' u (hsub hu)).1,(hstate' u (hsub hu)).2.1⟩)
    hxAc hmAc hyAc hnAc hd hder'
  rw [hstart.1,hstart.2] at he
  simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero,mul_zero] at he
  exact ⟨by nlinarith [sq_nonneg (y t-x t),sq_nonneg (n t-m t)],by nlinarith [sq_nonneg (y t-x t),sq_nonneg (n t-m t)]⟩

end
end ViramelisIV
#print axioms ViramelisIV.bounded_derivative_absolutely_continuous
#print axioms ViramelisIV.ac_matches_active_segment
