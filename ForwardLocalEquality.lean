module
public import RightODEUnique

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem forward_local_equality_global (z w : ℝ→ℝ×ℝ) (s T : ℝ)
    (hst : s≤T) (hz : Continuous z) (hw : Continuous w) (hs : z s=w s)
    (hloc : ∀ u∈Ico s T,z u=w u → ∃ V>u,∀ t∈Icc u (min V T),z t=w t) :
    ∀ t∈Icc s T,z t=w t := by
  let E:=Icc s T ∩ ⋂ r : {r : ℝ // r∈Icc (0:ℝ) 1}, {t : ℝ | z (s+r.1*(t-s))=w (s+r.1*(t-s))}
  have hc : IsCompact E := by
    apply isCompact_Icc.inter_right
    apply isClosed_iInter
    intro r
    exact isClosed_eq (hz.comp (by fun_prop)) (hw.comp (by fun_prop))
  have hsE : s∈E := by
    refine ⟨⟨le_rfl,hst⟩,mem_iInter.mpr ?_⟩
    intro r
    change z (s+r.1*(s-s))=w (s+r.1*(s-s))
    simpa using hs
  obtain ⟨u,hu⟩ := hc.exists_isGreatest ⟨s,hsE⟩
  have hus : s≤u := hu.1.1.1
  have huT : u≤T := hu.1.1.2
  have he (v : ℝ) (hv : v∈Icc s u) : z v=w v := by
    rcases eq_or_lt_of_le hus with he|hlt
    · have hvs : v=s := by linarith [hv.1,hv.2]
      rw [hvs,hs]
    · let r : {r : ℝ // r∈Icc (0:ℝ) 1} := ⟨(v-s)/(u-s),⟨div_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hus),
        (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hv.2])⟩⟩
      have hh := mem_iInter.mp hu.1.2 r
      change z (s+r.1*(u-s))=w (s+r.1*(u-s)) at hh
      have harg : s+r.1*(u-s)=v := by dsimp [r]; field_simp [sub_ne_zero.mpr hlt.ne']; ring
      rw [harg] at hh
      exact hh
  have huEq : u=T := by
    by_contra hn
    have hut : u<T := lt_of_le_of_ne huT hn
    obtain ⟨V,hV,hmatch⟩ := hloc u ⟨hus,hut⟩ (he u ⟨hus,le_rfl⟩)
    let p:=min V T
    have hup : u<p := lt_min hV hut
    have hpT : p≤T := min_le_right _ _
    have hpE : p∈E := by
      refine ⟨⟨le_trans hus hup.le,hpT⟩,mem_iInter.mpr ?_⟩
      intro r
      let v:=s+r.1*(p-s)
      have hvs : s≤v := by unfold v; linarith [mul_nonneg r.2.1 (sub_nonneg.mpr (le_trans hus hup.le))]
      have hvp : v≤p := by
        have hh := mul_le_mul_of_nonneg_right r.2.2 (sub_nonneg.mpr (le_trans hus hup.le))
        unfold v
        linarith
      change z v=w v
      by_cases hvu : v≤u
      · exact he v ⟨hvs,hvu⟩
      · exact hmatch v ⟨(lt_of_not_ge hvu).le,hvp⟩
    exact (not_lt_of_ge (hu.2 hpE)) hup
  intro t ht
  apply he t
  rwa [huEq]

end
end ViramelisIV
#print axioms ViramelisIV.forward_local_equality_global