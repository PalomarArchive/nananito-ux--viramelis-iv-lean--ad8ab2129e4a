module
public import ShootingPicardSmooth

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section
set_option maxHeartbeats 1000000

theorem shooting_cm_lift_lipschitz (p:ShootingFullParams) (A N:ℝ) (L:ℝ≥0)
    (hA:0<A) (hN:N<center p.1) (hb:center p.1<1) (hη:0<p.2.2.1)
    (hLip : LipschitzOnWith L (fun v=>jointFullShootingField (p,v)) (Icc (0:ℝ) 1 ×ˢ Icc A N)) :
    LipschitzOnWith L (fun W:ShotPaths=>shotCMLift (p,W)) (shootingPathBox A N) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro W hW V hV
  obtain ⟨hmW,hgW⟩:=shot_cm_denominators_on_box p W A N hA hN hb hη hW
  obtain ⟨hmV,hgV⟩:=shot_cm_denominators_on_box p V A N hA hN hb hη hV
  rw [dist_eq_norm,dist_eq_norm]
  have hpt (v:SmoothUnitInterval) :
      max ‖(shotCMLift (p,W)).1 v-(shotCMLift (p,V)).1 v‖
          ‖(shotCMLift (p,W)).2 v-(shotCMLift (p,V)).2 v‖≤(L:ℝ)*‖W-V‖ := by
    have hh := hLip.dist_le_mul (W.1 v,W.2 v) (hW v) (V.1 v,V.2 v) (hV v)
    rw [←shot_cm_lift_eval (p,W) hmW hgW v,←shot_cm_lift_eval (p,V) hmV hgV v] at hh
    rw [Prod.dist_eq,Prod.dist_eq,dist_eq_norm,dist_eq_norm,dist_eq_norm,dist_eq_norm] at hh
    have hx := (W.1-V.1).norm_coe_le_norm v
    have hm := (W.2-V.2).norm_coe_le_norm v
    change ‖W.1 v-V.1 v‖≤‖W.1-V.1‖ at hx
    change ‖W.2 v-V.2 v‖≤‖W.2-V.2‖ at hm
    have hmax : max ‖W.1 v-V.1 v‖ ‖W.2 v-V.2 v‖≤‖W-V‖ := by
      change max ‖W.1 v-V.1 v‖ ‖W.2 v-V.2 v‖≤max ‖W.1-V.1‖ ‖W.2-V.2‖
      exact max_le_max hx hm
    exact le_trans hh (mul_le_mul_of_nonneg_left hmax L.2)
  change max ‖(shotCMLift (p,W)).1-(shotCMLift (p,V)).1‖
    ‖(shotCMLift (p,W)).2-(shotCMLift (p,V)).2‖≤_
  apply max_le
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro v
    exact le_trans (le_max_left _ _) (hpt v)
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro v
    exact le_trans (le_max_right _ _) (hpt v)

theorem shooting_picard_map_lipschitz (I:ShootingFullParams→ℝ×ℝ) (p:ShootingFullParams) (A N:ℝ)
    (D L:ℝ≥0) (hA:0<A) (hN:N<center p.1) (hb:center p.1<1) (hη:0<p.2.2.1)
    (hLip : LipschitzOnWith L (fun v=>jointFullShootingField (p,v)) (Icc (0:ℝ) 1 ×ˢ Icc A N)) :
    LipschitzOnWith (D*L) (fun W=>shootingPicardMap I D (p,W)) (shootingPathBox A N) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro W hW V hV
  have hh:=(shooting_cm_lift_lipschitz p A N L hA hN hb hη hLip).dist_le_mul W hW V hV
  rw [dist_eq_norm,dist_eq_norm] at hh
  have hpx : (shootingPicardMap I D (p,W)).1-(shootingPicardMap I D (p,V)).1=
      (D:ℝ) • unitPrimitiveCLM ((shotCMLift (p,W)).1-(shotCMLift (p,V)).1) := by
    unfold shootingPicardMap
    rw [map_sub,smul_sub]
    ext t
    simp only [ContinuousMap.sub_apply,ContinuousMap.add_apply]
    ring
  have hpm : (shootingPicardMap I D (p,W)).2-(shootingPicardMap I D (p,V)).2=
      (D:ℝ) • unitPrimitiveCLM ((shotCMLift (p,W)).2-(shotCMLift (p,V)).2) := by
    unfold shootingPicardMap
    rw [map_sub,smul_sub]
    ext t
    simp only [ContinuousMap.sub_apply,ContinuousMap.add_apply]
    ring
  rw [dist_eq_norm,dist_eq_norm]
  change max ‖(shootingPicardMap I D (p,W)).1-(shootingPicardMap I D (p,V)).1‖
    ‖(shootingPicardMap I D (p,W)).2-(shootingPicardMap I D (p,V)).2‖≤((D:ℝ)*(L:ℝ))*‖W-V‖
  rw [hpx,hpm]
  have hnorm (f:C(SmoothUnitInterval,ℝ)) : ‖(D:ℝ) • unitPrimitiveCLM f‖≤(D:ℝ)*‖f‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    rw [abs_of_nonneg (show (0:ℝ)≤D from D.2)]
    apply mul_le_mul_of_nonneg_left _ D.2
    exact le_trans (unitPrimitiveCLM.le_opNorm f) (by nlinarith [mul_le_mul_of_nonneg_right unit_primitive_norm (norm_nonneg f)])
  apply max_le
  · calc
      _≤(D:ℝ)*‖(shotCMLift (p,W)).1-(shotCMLift (p,V)).1‖ := hnorm _
      _≤(D:ℝ)*‖shotCMLift (p,W)-shotCMLift (p,V)‖ := mul_le_mul_of_nonneg_left (le_max_left _ _) D.2
      _≤(D:ℝ)*((L:ℝ)*‖W-V‖) := mul_le_mul_of_nonneg_left hh D.2
      _= _ := by ring
  · calc
      _≤(D:ℝ)*‖(shotCMLift (p,W)).2-(shotCMLift (p,V)).2‖ := hnorm _
      _≤(D:ℝ)*‖shotCMLift (p,W)-shotCMLift (p,V)‖ := mul_le_mul_of_nonneg_left (le_max_right _ _) D.2
      _≤(D:ℝ)*((L:ℝ)*‖W-V‖) := mul_le_mul_of_nonneg_left hh D.2
      _= _ := by ring

end
end ViramelisIV
#print axioms ViramelisIV.shooting_cm_lift_lipschitz
#print axioms ViramelisIV.shooting_picard_map_lipschitz
