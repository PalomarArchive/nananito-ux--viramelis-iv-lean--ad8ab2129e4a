module
public import ShootingTimeChange
public import ClampedODE

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem finite_shooting_height_clamp_lipschitz (m : ℝ→ℝ) (T : ℝ)
    (hT : 0≤T) (hcm : Continuous m)
    (hmd : ∀ t∈Icc 0 T,∃ v,|v|≤1 ∧ HasDerivAt m v t) :
    LipschitzWith 1 (fun t=>m (clampReal 0 T t)) := by
  let q:=fun t=>clampReal 0 T t
  have hq : ∀ t,q t∈Icc 0 T := fun t=>clampReal_mem 0 T t hT
  have hm : LipschitzOnWith 1 m (Icc 0 T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    choose v hv using hmd
    let V:=fun t=>if h:t∈Icc 0 T then v t h else 0
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
    rcases lt_trichotomy x y with h|h|h
    · have hsub : Icc x y⊆Icc 0 T := fun t ht=>⟨le_trans hx.1 ht.1,le_trans ht.2 hy.2⟩
      have hh := derivative_abs_endpoint m V x y 1 h hcm.continuousOn
        (fun z hz=>by simpa only [V,dite_eq_left (hsub (Ioo_subset_Icc_self hz))] using (hv z (hsub (Ioo_subset_Icc_self hz))).2)
        (fun z hz=>by simpa only [V,dite_eq_left (hsub (Ioo_subset_Icc_self hz))] using (hv z (hsub (Ioo_subset_Icc_self hz))).1)
      rw [abs_sub_comm,abs_of_nonpos (sub_nonpos.mpr h.le)]
      linarith
    · simp [h]
    · have hsub : Icc y x⊆Icc 0 T := fun t ht=>⟨le_trans hy.1 ht.1,le_trans ht.2 hx.2⟩
      have hh := derivative_abs_endpoint m V y x 1 h hcm.continuousOn
        (fun z hz=>by simpa only [V,dite_eq_left (hsub (Ioo_subset_Icc_self hz))] using (hv z (hsub (Ioo_subset_Icc_self hz))).2)
        (fun z hz=>by simpa only [V,dite_eq_left (hsub (Ioo_subset_Icc_self hz))] using (hv z (hsub (Ioo_subset_Icc_self hz))).1)
      rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
      simpa only [one_mul] using hh
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hm.dist_le_mul (q x) (hq x) (q y) (hq y)
  exact le_trans h (by simpa only [NNReal.coe_one,one_mul] using (clampReal_lipschitz 0 T).dist_le_mul x y)

end
end ViramelisIV
#print axioms ViramelisIV.finite_shooting_height_clamp_lipschitz
