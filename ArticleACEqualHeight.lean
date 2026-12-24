module
public import ACCriticalHeightEnergy
public import ACFirstActiveLevel
public import ACStripInvariant

@[expose] public section


open Set Filter MeasureTheory Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem ac_height_x_antitone (q k η s:ℝ) (x m B:ℝ→ℝ)
    (hsol:interiorACFilippovAfter (leftThreshold q) (center q) (height q) k η s x m B) :
    AntitoneOn x (Ici s) := by
  intro v hv w hw hvw
  have hs:=ac_filippov_after_mono (leftThreshold q) (center q) (height q) k η s v x m B hsol hv
  obtain ⟨hxAc,_,hd⟩:=hs.2 w hvw
  have hder:∀ᵐ t ∂volume,t∈Icc v w → deriv x t≤0 := by
    filter_upwards [hd] with t ht
    intro ht'
    rw [((ht ht').1).deriv]
    have hst:=(hs.1 t ht'.1).1
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hst.1.le (sub_nonneg.mpr hst.2.le))
      (by linarith [full_gain_height_bound q (m t) (height q)])
  exact ac_nonincreasing_endpoint x v w hvw hxAc hder

theorem article_ac_equal_height_regime (q k η s:ℝ) (x m B:ℝ→ℝ)
    (hq:1/2<q) (hq1:q≤1) (hk:0≤k) (hη:0<η)
    (hsol:interiorACFilippovAfter (leftThreshold q) (center q) (height q) k η s x m B) :
    (k≠shootingK0 (center q) ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (extinctionM k))) ∨
    (k=shootingK0 (center q) ∧ ∃ r∈Ioo (0:ℝ) 1,Tendsto x atTop (𝓝 r) ∧ Tendsto m atTop (𝓝 (center q))) := by
  let a:=leftThreshold q
  let b:=center q
  let H:=height q
  have hb:0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have hab:a<b := by unfold a b leftThreshold center; linarith
  have hab2:2*b=1+a := by unfold a b leftThreshold center; ring
  have hH:H=(1-b)^2/2 := by unfold H b height center; ring
  have hH0:0<H := by rw [hH]; exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hb.2.ne')) (by norm_num)
  have hanti:=ac_height_x_antitone q k η s x m B hsol
  obtain ⟨r,hr0,hr1,hxr⟩:=antitone_tail_limit x s 0 (x s) hanti
    (fun t ht=>⟨(hsol.1 t ht).1.1.le,hanti (show s∈Ici s by simp) ht ht⟩)
  have hrl:r<1 := lt_of_le_of_lt hr1 (hsol.1 s le_rfl).1.2
  rcases eq_or_lt_of_le hr0 with he|hr
  · rw [←he] at hxr
    have hkneq:k≠shootingK0 b := by
      intro hk'
      have hk0:0<k := by rw [hk']; unfold shootingK0; exact div_pos (by norm_num) (mul_pos (by norm_num) hb.1)
      have hk1:k≤1 := by
        rw [hk']
        unfold shootingK0
        apply (div_le_one (mul_pos (by norm_num) hb.1)).mpr
        unfold b center
        linarith
      have hd:1/2-k*b=0 := by rw [hk']; unfold shootingK0; field_simp [hb.1.ne']; ring
      exact ac_critical_height_x_not_zero a b H k η s x m B hab2 hab ⟨hb.1.le,hb.2.le⟩ hH ⟨hk0,hk1⟩ hd hη hsol hxr
    exact Or.inl ⟨hkneq,hxr,ac_normal_limit_given_x_zero a b H k η s x m B ⟨hb.1.le,hb.2.le⟩ hk hη hsol hxr⟩
  · have hm:=ac_positive_x_limit_at_height_center a b H k η s (x s) r x m B ⟨hb.1.le,hb.2.le⟩ hab2 hH hH0 hη
      (hsol.1 s le_rfl).1.2 hr hsol (fun t ht=>hanti (show s∈Ici s by simp) ht ht) hxr
    have hd:=ac_center_limit_requires_critical a b H k η s r x m B hab hb hη hsol hxr hm
    have hk':k=shootingK0 b := by
      unfold shootingK0
      apply (eq_div_iff (show 2*b≠0 by exact mul_ne_zero (by norm_num) hb.1.ne')).mpr
      nlinarith
    exact Or.inr ⟨hk',r,⟨hr,hrl⟩,hxr,hm⟩

theorem article_ac_equal_height_off_center_limit (q k η s r:ℝ) (x m B:ℝ→ℝ)
    (hq:1/2<q) (hq1:q≤1) (hη:0<η)
    (hk:k=shootingK0 (center q))
    (hsol:interiorACFilippovAfter (leftThreshold q) (center q) (height q) k η s x m B)
    (hstart:m s≠center q)
    (hx:Tendsto x atTop (𝓝 r)) (hm:Tendsto m atTop (𝓝 (center q))) :
    r<k := by
  let a:=leftThreshold q
  let b:=center q
  let H:=height q
  have hb:0<b ∧ b<1 := by unfold b center; constructor <;> linarith
  have hab:a<b := by unfold a b leftThreshold center; linarith
  have hab2:2*b=1+a := by unfold a b center leftThreshold; ring
  have hH:H=(1-b)^2/2 := by unfold H b height center; ring
  have hH0:0<H := by rw [hH]; exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hb.2.ne')) (by norm_num)
  have hd:1/2-k*b=0 := by rw [hk]; change 1/2 - shootingK0 b*b=0; unfold shootingK0; field_simp [hb.1.ne']; norm_num
  by_contra hn
  push Not at hn
  have hanti:=ac_height_x_antitone q k η s x m B hsol
  have hxge (t:ℝ) (ht:s≤t) : k≤x t := by
    have hh:r≤x t := by
      apply le_of_tendsto hx
      filter_upwards [eventually_ge_atTop t] with u hu
      exact hanti ht (le_trans ht hu) hu
    exact hn.trans hh
  have hxgt (t:ℝ) (ht:s<t) (hmb:m t≠b) : k<x t := by
    rcases (hxge t ht.le).eq_or_lt with he|h
    · exfalso
      have hmin : IsLocalMin x t := by
        filter_upwards [Ioi_mem_nhds ht] with u hu
        rw [←he]
        exact hxge u hu.le
      have hxd:=ac_x_smooth a b H k η s x m B hsol t ht
      have hzero:=hmin.hasDerivAt_eq_zero hxd
      have hF : fullF a H (m t)<0 := by
        have hdist:0 < |m t-b| := abs_pos.mpr (sub_ne_zero.mpr hmb)
        have hh:=critical_height_deviation_gain a b H (m t) |m t-b| hab2 hH hdist.le le_rfl
        exact lt_of_le_of_lt hh (neg_neg_of_pos (lt_min hH0 (div_pos (sq_pos_of_pos hdist) (by norm_num))))
      have hx0:= (hsol.1 t ht.le).1
      have hneg: X (x t)*fullF a H (m t)<0 := mul_neg_of_pos_of_neg (mul_pos hx0.1 (sub_pos.mpr hx0.2)) hF
      linarith
    · exact h
  have hB (t:ℝ) (v:ℝ) : activeB b k (x t) v=(v-b)*(x t-k) := by unfold activeB; nlinarith
  rcases lt_or_gt_of_ne hstart with hbelow|habove
  · let d:=(max a (m s)+b)/2
    have hmax:max a (m s)<b := max_lt hab hbelow
    have had:a<d := by unfold d; linarith [le_max_left a (m s)]
    have hmd:m s<d := by unfold d; linarith [le_max_right a (m s)]
    have hdb:d<b := by unfold d; linarith
    obtain ⟨T,hT⟩:=eventually_atTop.mp (hm (Ioi_mem_nhds hdb))
    let U:=max (s+1) T
    have hU:s<U := by unfold U; linarith [le_max_left (s+1) T]
    have hmU:d<m U := hT U (le_max_right _ _)
    obtain ⟨_,hmAc,_⟩:=hsol.2 U hU.le
    obtain ⟨t,ht,he,hbefore⟩:=ac_first_wall_contact (fun u=>-m u) s U (-d) hU hmAc.fun_neg (by linarith) (by linarith)
    have hmt:m t=d := by linarith
    have hb' : ∀ u∈Ico s t,m u<d := fun u hu=>by have hh:=hbefore u hu; linarith
    have hh:=ac_first_lower_contact_nonnegative a b H k η s t d x m B hη ht.1 had hsol hmt hb'
    have hxt:=hxgt t ht.1 (by rw [hmt]; exact hdb.ne)
    rw [hB] at hh
    exact (not_lt_of_ge hh) (mul_neg_of_neg_of_pos (sub_neg.mpr hdb) (sub_pos.mpr hxt))
  · let d:=(m s+b)/2
    have hbd:b<d := by unfold d; linarith
    have hdm:d<m s := by unfold d; linarith
    obtain ⟨T,hT⟩:=eventually_atTop.mp (hm (Iio_mem_nhds hbd))
    let U:=max (s+1) T
    have hU:s<U := by unfold U; linarith [le_max_left (s+1) T]
    have hmU:m U<d := hT U (le_max_right _ _)
    obtain ⟨_,hmAc,_⟩:=hsol.2 U hU.le
    obtain ⟨t,ht,hmt,hbefore⟩:=ac_first_wall_contact m s U d hU hmAc hdm hmU.le
    have hh:=ac_first_active_level_approach_nonpositive a b H k η s t d x m B (lt_trans hab hbd) hη ht.1 hsol hmt hbefore
    have hxt:=hxgt t ht.1 (by rw [hmt]; exact hbd.ne')
    rw [hB] at hh
    exact (not_lt_of_ge hh) (mul_pos (sub_pos.mpr hbd) (sub_pos.mpr hxt))

end
end ViramelisIV
#print axioms ViramelisIV.ac_height_x_antitone
#print axioms ViramelisIV.article_ac_equal_height_regime
#print axioms ViramelisIV.article_ac_equal_height_off_center_limit
