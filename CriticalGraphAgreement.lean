module
public import ShootingSectionClassification
public import JointPerturbedGraph

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem critical_connection_agrees_with_local_graph (x m G : ℝ→ℝ) (S a b l n H c k η d : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b) (hη : 0<η)
    (hk : k<shootingK0 b) (hf : activeF b H c l=0) (hFn : shootingF b k n=1)
    (hFa : 0<shootingF b k a) (hFl : shootingF b k l<1)
    (hS : 0<S) (hstart : m 0=a ∧ x 0=shootingF b k a) (hcm : Continuous m)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a n)
    (hinside : ∀ t>0,m t∈Ioo a n)
    (hxd : ∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (shootingW b k x m t) t)
    (hms : l<m S) (hu : 1-x S<d)
    (hGlim : Tendsto G (𝓝[>] 0) (𝓝 n))
    (hG : ∀ u∈Ioo 0 d,l<G u ∧ G u<n ∧ HasDerivAt G
      (-(shootingF b k (G u)-(1-u))/(X (1-u)*shootingG b H c η (G u))) u)
    (hxlim : Tendsto x atTop (𝓝 1)) (hmlim : Tendsto m atTop (𝓝 n)) :
    m S=G (1-x S) := by
  have hh:=shooting_section_side_classification x m G S a b l n H c k η d hb ha hl hη hk hf hFn hFa hFl hS hstart hcm
    (fun t ht _=>(hstate t ht).1) (fun t ht _=>hxd t ht) (fun t ht _=>hmd t ht)
    ⟨hms,(hinside S hS).2⟩ hu hGlim hG (Or.inr (Or.inr ⟨hxlim,hmlim,fun t ht=>(hstate t ht).2⟩))
  rcases lt_trichotomy (m S) (G (1-x S)) with h|h|h
  · obtain ⟨t,ht,he,_⟩:=hh.2 h
    exact False.elim ((ne_of_gt (hinside t (hS.trans ht)).1) he)
  · exact h
  · obtain ⟨t,ht,he,_⟩:=hh.1 h
    exact False.elim ((ne_of_lt (hinside t (hS.trans ht)).2) he)

end
end ViramelisIV
#print axioms ViramelisIV.critical_connection_agrees_with_local_graph
