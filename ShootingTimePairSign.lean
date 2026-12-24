module
public import ShootingConnectionBranches

@[expose] public section


open Set Filter
namespace ViramelisIV
noncomputable section

theorem shooting_time_pair_sign (x m E : ℝ→ℝ) (a b l n k R T u v : ℝ)
    (hb : 0<b ∧ b<1) (ha : 0<a ∧ a<l) (hl : l<n ∧ n<b) (hk : k<shootingK0 b)
    (hK : 1/2<shootingK0 b) (hs : 1/2<x 0 ∧ x 0<1)
    (hT : 0<T ∧ T<R) (hu : u∈Ioo 0 T) (hv : v∈Ioo T R)
    (hTl : m T=l) (hpair : x u=x v)
    (hstate : ∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a n)
    (hEpos : ∀ t≥0,0<E t)
    (hcm : Continuous m)
    (hEd : ∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t)
    (hmd : ∀ t≥0,HasDerivAt m (shootingW b k x m t) t)
    (hmmono : StrictMonoOn m (Ici 0)) (hanti : StrictAntiOn x (Icc 0 T))
    (hmono : StrictMonoOn x (Ici T)) :
    E u*(shootingH b (m u)-(shootingH b l/X (x 0))*X (x u)) <
      E v*(shootingH b (m v)-(shootingH b l/X (x 0))*X (x v)) := by
  have huv : u<v := lt_trans hu.2 hv.1
  have hEc : ContinuousOn E (Icc u v) :=
    fun z hz=>(hEd z (le_trans hu.1.le hz.1)).continuousAt.continuousWithinAt
  have hh : E v<E u := shooting_E_antitone E m b k u v huv hb.1 hk
    (fun z hz=>⟨hEpos z (le_trans hu.1.le hz.1.le),lt_of_le_of_lt (hstate z (le_trans hu.1.le hz.1.le)).2.2 hl.2⟩)
    hEc (fun z hz=>hEd z (le_trans hu.1.le hz.1.le))
  have hml : m u<l := by rw [←hTl]; exact hmmono hu.1.le hT.1.le hu.2
  have hmv : l<m v := by rw [←hTl]; exact hmmono hT.1.le (lt_trans hT.1 hv.1).le hv.1
  have hH := shooting_h_strictMono b hb.1
  have hHu : shootingH b (m u)<shootingH b l :=
    hH ⟨lt_of_lt_of_le ha.1 (hstate u hu.1.le).2.1,lt_trans hml (lt_trans hl.1 hl.2)⟩
      ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩ hml
  have hHv : shootingH b l<shootingH b (m v) :=
    hH ⟨lt_trans ha.1 ha.2,lt_trans hl.1 hl.2⟩
      ⟨lt_of_lt_of_le ha.1 (hstate v (lt_trans hT.1 hv.1).le).2.1,
        lt_of_le_of_lt (hstate v (lt_trans hT.1 hv.1).le).2.2 hl.2⟩ hmv
  have hH0 : 0<shootingH b l := div_pos (lt_trans ha.1 ha.2) (sub_pos.mpr (lt_trans hl.1 hl.2))
  have hxs : x u≤x 0 := (hanti ⟨le_rfl,hT.1.le⟩ ⟨hu.1.le,hu.2.le⟩ hu.1).le
  have hweighted : x u≤shootingK0 b → E u*shootingH b (m u)≤E v*shootingH b (m v) := by
    intro hx
    have Hc : ContinuousOn (fun t=>shootingH b (m t)) (Icc u v) := by
      intro t ht
      have hh := hstate t (le_trans hu.1.le ht.1)
      have hd : m t≠b := (lt_of_le_of_lt hh.2.2 hl.2).ne
      exact ((shootingH_derivative b (m t) hd).continuousAt.comp hcm.continuousAt).continuousWithinAt
    apply shooting_Eh_monotone E x m b k u v huv hb.1 _ (hEc.mul Hc)
      (fun z hz=>hmd z (le_trans hu.1.le hz.1.le)) (fun z hz=>hEd z (le_trans hu.1.le hz.1.le))
    intro z hz
    have hz0 : 0≤z := le_trans hu.1.le hz.1.le
    refine ⟨(hEpos z hz0).le,lt_of_le_of_lt (hstate z hz0).2.2 hl.2,?_⟩
    by_cases h : z≤T
    · exact le_trans (hanti.antitoneOn ⟨hu.1.le,hu.2.le⟩ ⟨hz0,h⟩ hz.1.le) hx
    · have h' : T≤z := le_of_lt (lt_of_not_ge h)
      have hh := hmono.monotoneOn h' hv.1.le hz.2.le
      rw [←hpair] at hh
      exact le_trans hh hx
  have hsgn:=shooting_pair_sign (x u) (shootingK0 b) (x 0) (E u) (E v)
    (shootingH b (m u)) (shootingH b (m v)) (shootingH b l)
    ⟨(hstate u hu.1.le).1.1,hxs⟩ hs hK.le ⟨hEpos v (lt_trans hT.1 hv.1).le,hh⟩ ⟨hHu,hHv⟩ hH0 hweighted
  rw [←hpair]
  linarith only [hsgn,show E v*(shootingH b (m v)-shootingH b l/X (x 0)*X (x u))-
    E u*(shootingH b (m u)-shootingH b l/X (x 0)*X (x u)) =
    E v*shootingH b (m v)-E u*shootingH b (m u)+(shootingH b l/X (x 0))*X (x u)*(E u-E v) by ring]

end
end ViramelisIV
#print axioms ViramelisIV.shooting_time_pair_sign
