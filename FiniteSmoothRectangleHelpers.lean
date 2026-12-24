module
public import ShootingPicardSegmentSmooth
public import JointFiniteFDerivLipschitz

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem finite_rectangle_field_lipschitz (F : ShootingFullParams×(ℝ×ℝ)→(ℝ×ℝ))
    (p0 p:ShootingFullParams) (ρ A N:ℝ) (hp:p∈closedBall p0 ρ)
    (hCD : ∀ z∈closedBall p0 ρ ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc A N),ContDiffAt ℝ 1 F z) :
    ∃ L:ℝ≥0,LipschitzOnWith L (fun v=>F (p,v)) (Icc (0:ℝ) 1 ×ˢ Icc A N) := by
  let S:=closedBall p0 ρ ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc A N)
  have hc : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have hcv : Convex ℝ S := (convex_closedBall _ _).prod ((convex_Icc 0 1).prod (convex_Icc A N))
  have hd : ContDiffOn ℝ 1 F S := fun z hz=>(hCD z hz).contDiffWithinAt
  obtain ⟨L,hL⟩:=hd.exists_lipschitzOnWith (by decide) hcv hc
  refine ⟨L,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro v hv w hw
  have hh:=hL.dist_le_mul (p,v) ⟨hp,hv⟩ (p,w) ⟨hp,hw⟩
  have he : dist (p,v) (p,w)=dist v w := by rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  rw [he] at hh
  exact hh

theorem continuous_rectangle_uniform_margin (Y : ℝ→(ℝ×ℝ)) (T A N:ℝ) (hT:0≤T)
    (hC:ContinuousOn Y (Icc 0 T))
    (hY:∀ t∈Icc (0:ℝ) T,Y t∈Ioo (0:ℝ) 1 ×ˢ Ioo A N) :
    ∃ δ>0,∀ t∈Icc (0:ℝ) T,Y t∈Icc δ (1-δ) ×ˢ Icc (A+δ) (N-δ) := by
  let S:=Icc (0:ℝ) T
  let x:=fun t=>(Y t).1
  let m:=fun t=>(Y t).2
  have hxC:ContinuousOn x S := continuous_fst.comp_continuousOn hC
  have hmC:ContinuousOn m S := continuous_snd.comp_continuousOn hC
  have hxK := isCompact_Icc.image_of_continuousOn hxC
  have hmK := isCompact_Icc.image_of_continuousOn hmC
  obtain ⟨xl,hxl,hxlmin⟩:=hxK.exists_isLeast ⟨x 0,⟨0,⟨le_rfl,hT⟩,rfl⟩⟩
  obtain ⟨xu,hxu,hxumax⟩:=hxK.exists_isGreatest ⟨x 0,⟨0,⟨le_rfl,hT⟩,rfl⟩⟩
  obtain ⟨ml,hml,hmlmin⟩:=hmK.exists_isLeast ⟨m 0,⟨0,⟨le_rfl,hT⟩,rfl⟩⟩
  obtain ⟨mu,hmu,hmumax⟩:=hmK.exists_isGreatest ⟨m 0,⟨0,⟨le_rfl,hT⟩,rfl⟩⟩
  obtain ⟨t1,ht1,he1⟩:=hxl
  obtain ⟨t2,ht2,he2⟩:=hxu
  obtain ⟨t3,ht3,he3⟩:=hml
  obtain ⟨t4,ht4,he4⟩:=hmu
  have h1:0<xl := he1 ▸ (hY t1 ht1).1.1
  have h2:xu<1 := he2 ▸ (hY t2 ht2).1.2
  have h3:A<ml := he3 ▸ (hY t3 ht3).2.1
  have h4:mu<N := he4 ▸ (hY t4 ht4).2.2
  let δ:=min (min xl (1-xu)) (min (ml-A) (N-mu))
  have hδ:0<δ := lt_min (lt_min h1 (sub_pos.mpr h2)) (lt_min (sub_pos.mpr h3) (sub_pos.mpr h4))
  refine ⟨δ,hδ,?_⟩
  intro t ht
  have hxlo:=hxlmin ⟨t,ht,rfl⟩
  have hxhi:=hxumax ⟨t,ht,rfl⟩
  have hmlo:=hmlmin ⟨t,ht,rfl⟩
  have hmhi:=hmumax ⟨t,ht,rfl⟩
  have hd1:δ≤xl := le_trans (min_le_left _ _) (min_le_left _ _)
  have hd2:δ≤1-xu := le_trans (min_le_left _ _) (min_le_right _ _)
  have hd3:δ≤ml-A := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd4:δ≤N-mu := le_trans (min_le_right _ _) (min_le_right _ _)
  exact ⟨⟨le_trans hd1 hxlo,by change x t≤1-δ; linarith⟩,⟨by change A+δ≤m t; linarith, by change m t≤N-δ; linarith⟩⟩

end
end ViramelisIV
#print axioms ViramelisIV.finite_rectangle_field_lipschitz
#print axioms ViramelisIV.continuous_rectangle_uniform_margin
