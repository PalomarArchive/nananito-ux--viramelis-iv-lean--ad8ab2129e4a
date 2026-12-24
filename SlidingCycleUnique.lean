module
public import ACAttractingCycle
public import FilippovDependence

@[expose] public section

open Set Filter
namespace ViramelisIV
noncomputable section

theorem sliding_periodic_trajectory_unique (a b H c k η P Q:ℝ) (x m B y n C:ℝ→ℝ)
    (ha:0<a) (hab:a<b) (hb:b<1) (hη:0<η)
    (hx:slidingPeriodicSolution a b H c k η P x m B)
    (hy:slidingPeriodicSolution a b H c k η Q y n C) :
    ∀ t≥0,x t=y t ∧ m t=n t := by
  obtain ⟨_,hcx,hcm,_,hs,hxd,hmd,hB,hstart,_,_⟩:=hx
  obtain ⟨_,hcy,hcn,_,hs',hyd,hnd,hC,hstart',_,_⟩:=hy
  have hsol:interiorFilippovAfter a b c k η 0 x m B := by
    refine ⟨hcx,hcm,?_,fun t _=>hxd t,fun t _=>hmd t,fun t _=>hB t⟩
    intro t _
    exact ⟨⟨(hs t).1,(hs t).2.1⟩,⟨lt_of_lt_of_le ha (hs t).2.2.1,lt_trans (hs t).2.2.2 hb⟩⟩
  have hsol':interiorFilippovAfter a b c k η 0 y n C := by
    refine ⟨hcy,hcn,?_,fun t _=>hyd t,fun t _=>hnd t,fun t _=>hC t⟩
    intro t _
    exact ⟨⟨(hs' t).1,(hs' t).2.1⟩,⟨lt_of_lt_of_le ha (hs' t).2.2.1,lt_trans (hs' t).2.2.2 hb⟩⟩
  exact filippov_path_global_uniqueness a b c k η 0 x m B y n C ha.le hab ⟨lt_trans ha hab,hb⟩ hη hsol hsol'
    (hstart.2.trans hstart'.2.symm) (hstart.1.trans hstart'.1.symm)

theorem periodic_state_future_range (P:ℝ) (x m:ℝ→ℝ)
    (hP:0<P) (hper:∀ t,x (t+P)=x t ∧ m (t+P)=m t) :
    range (fun t=> (x t,m t)) = (fun t=> (x t,m t)) '' Ici 0 := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨N,hN⟩:=exists_nat_gt ((-t)/P)
    have hT:0≤t+(N:ℝ)*P := by
      have hh : -t < (N:ℝ)*P := (div_lt_iff₀ hP).mp hN
      linarith
    have hiter:∀ j:ℕ,x (t+(j:ℝ)*P)=x t ∧ m (t+(j:ℝ)*P)=m t := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.cast_succ,show t+((j:ℝ)+1)*P=t+(j:ℝ)*P+P by ring]
        exact ⟨(hper _).1.trans ih.1,(hper _).2.trans ih.2⟩
    exact ⟨t+(N:ℝ)*P,hT,Prod.ext (hiter N).1 (hiter N).2⟩
  · rintro ⟨t,_,rfl⟩
    exact ⟨t,rfl⟩

theorem sliding_periodic_orbit_unique (a b H c k η P Q:ℝ) (x m B y n C:ℝ→ℝ)
    (ha:0<a) (hab:a<b) (hb:b<1) (hη:0<η)
    (hx:slidingPeriodicSolution a b H c k η P x m B)
    (hy:slidingPeriodicSolution a b H c k η Q y n C) :
    range (fun t=>(x t,m t))=range (fun t=>(y t,n t)) := by
  have hu:=sliding_periodic_trajectory_unique a b H c k η P Q x m B y n C ha hab hb hη hx hy
  rw [periodic_state_future_range P x m hx.1 hx.2.2.2.1,periodic_state_future_range Q y n hy.1 hy.2.2.2.1]
  exact image_congr (fun t ht=>Prod.ext (hu t ht).1 (hu t ht).2)

end
end ViramelisIV
#print axioms ViramelisIV.sliding_periodic_trajectory_unique
#print axioms ViramelisIV.periodic_state_future_range
#print axioms ViramelisIV.sliding_periodic_orbit_unique
