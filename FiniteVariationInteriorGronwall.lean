module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.Gronwall
public import FiniteFamilyVariationCont

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 600000

theorem finite_variation_interior_gronwall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ→E→E) (K : NNReal) (v w v' w' : ℝ→E) (T ev ew : ℝ)
    (hT : 0<T) (hLip : ∀ t,LipschitzWith K (F t))
    (hvC : ContinuousOn v (Icc 0 T)) (hwC : ContinuousOn w (Icc 0 T))
    (hvd : ∀ t∈Ioo 0 T,HasDerivAt v (v' t) t)
    (hwd : ∀ t∈Ioo 0 T,HasDerivAt w (w' t) t)
    (hve : ∀ t∈Ioo 0 T,dist (v' t) (F t (v t))≤ev)
    (hwe : ∀ t∈Ioo 0 T,dist (w' t) (F t (w t))≤ew) :
    ∀ t∈Icc 0 T,dist (v t) (w t)≤gronwallBound (dist (v 0) (w 0)) K (ev+ew) t := by
  intro t ht
  by_cases ht0 : t=0
  · rw [ht0,gronwallBound_x0]
  have htpos : 0<t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hvC0 : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (v 0)) := by
    have hc:=hvC 0 ⟨le_rfl,hT.le⟩
    apply hc.mono_left
    have he : 𝓝[>] (0:ℝ)=𝓝[Ioi (0:ℝ) ∩ Iio T] 0 := by
      rw [nhdsWithin_inter,nhdsWithin_eq_nhds.mpr (Iio_mem_nhds hT),inf_eq_left.mpr nhdsWithin_le_nhds]
    rw [he]
    exact nhdsWithin_mono _ (fun s hs=>⟨hs.1.le,hs.2.le⟩)
  have hwC0 : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (w 0)) := by
    have hc:=hwC 0 ⟨le_rfl,hT.le⟩
    apply hc.mono_left
    have he : 𝓝[>] (0:ℝ)=𝓝[Ioi (0:ℝ) ∩ Iio T] 0 := by
      rw [nhdsWithin_inter,nhdsWithin_eq_nhds.mpr (Iio_mem_nhds hT),inf_eq_left.mpr nhdsWithin_le_nhds]
    rw [he]
    exact nhdsWithin_mono _ (fun s hs=>⟨hs.1.le,hs.2.le⟩)
  have hg : Continuous (fun z:ℝ×ℝ=>gronwallBound z.1 K (ev+ew) z.2) := by
    unfold gronwallBound
    split_ifs
    · fun_prop
    · fun_prop
  have hlim : Tendsto (fun s:ℝ=>gronwallBound (dist (v s) (w s)) K (ev+ew) (t-s)) (𝓝[>] 0)
      (𝓝 (gronwallBound (dist (v 0) (w 0)) K (ev+ew) t)) := by
    have hs0 : Tendsto (fun s:ℝ=>t-s) (𝓝[>] (0:ℝ)) (𝓝 t) := by
      simpa only [sub_zero,id_eq] using (tendsto_const_nhds (x:=t)).sub (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0))
    have h2 : Tendsto (fun s:ℝ=>(dist (v s) (w s),t-s)) (𝓝[>] (0:ℝ)) (𝓝 (dist (v 0) (w 0),t)) := (hvC0.dist hwC0).prodMk_nhds hs0
    have h3 := (hg.continuousAt (x:=(dist (v 0) (w 0),t))).tendsto.comp h2
    exact h3
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htpos)] with s hs hst
  have hspos : 0<s := hs
  have hsub : Icc s t⊆Icc 0 T := fun u hu=>⟨hspos.le.trans hu.1,hu.2.trans ht.2⟩
  exact dist_le_of_approx_trajectories_ODE (v:=F) (K:=K) (f:=v) (g:=w) (f':=v') (g':=w')
    (a:=s) (b:=t) (εf:=ev) (εg:=ew) (δ:=dist (v s) (w s)) hLip
    (hvC.mono hsub)
    (fun u hu=>(hvd u ⟨lt_of_lt_of_le hspos hu.1,lt_of_lt_of_le hu.2 ht.2⟩).hasDerivWithinAt)
    (fun u hu=>hve u ⟨lt_of_lt_of_le hspos hu.1,lt_of_lt_of_le hu.2 ht.2⟩)
    (hwC.mono hsub)
    (fun u hu=>(hwd u ⟨lt_of_lt_of_le hspos hu.1,lt_of_lt_of_le hu.2 ht.2⟩).hasDerivWithinAt)
    (fun u hu=>hwe u ⟨lt_of_lt_of_le hspos hu.1,lt_of_lt_of_le hu.2 ht.2⟩)
    le_rfl t ⟨hst.le,le_rfl⟩

end
end ViramelisIV
#print axioms ViramelisIV.finite_variation_interior_gronwall
