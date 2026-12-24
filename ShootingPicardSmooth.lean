module
public import ShootingCMLiftSmooth
public import UnitPrimitiveCLM

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

abbrev ShotPaths := C(SmoothUnitInterval,ℝ)×C(SmoothUnitInterval,ℝ)

def shootingPathBox (A N : ℝ) : Set ShotPaths :=
  {W | ∀ v:SmoothUnitInterval,(W.1 v,W.2 v)∈Icc (0:ℝ) 1 ×ˢ Icc A N}

theorem shot_cm_denominators_on_box (p:ShootingFullParams) (W:ShotPaths) (A N:ℝ)
    (hA:0<A) (hN:N<center p.1) (hb:center p.1<1) (hη:0<p.2.2.1)
    (hW:W∈shootingPathBox A N) :
    (∀ v,shotCMMden (p,W) v≠0) ∧ (∀ v,shotCMGden (p,W) v≠0) := by
  have hm (v:SmoothUnitInterval) : 0<W.2 v ∧ W.2 v<center p.1 :=
    ⟨lt_of_lt_of_le hA (hW v).2.1,lt_of_le_of_lt (hW v).2.2 hN⟩
  constructor
  · intro v
    change center p.1-W.2 v≠0
    exact (sub_pos.mpr (hm v).2).ne'
  · intro v
    change p.2.2.1*W.2 v*(1-W.2 v)*(center p.1-W.2 v)≠0
    exact (mul_pos (mul_pos (mul_pos hη (hm v).1) (sub_pos.mpr (lt_trans (hm v).2 hb))) (sub_pos.mpr (hm v).2)).ne'

def shootingPicardMap (I : ShootingFullParams→ℝ×ℝ) (D : ℝ)
    (z:ShootingFullParams×ShotPaths) : ShotPaths :=
  (ContinuousMap.const SmoothUnitInterval (I z.1).1+D • unitPrimitiveCLM (shotCMLift z).1,
   ContinuousMap.const SmoothUnitInterval (I z.1).2+D • unitPrimitiveCLM (shotCMLift z).2)

theorem shooting_picard_map_smooth (I : ShootingFullParams→ℝ×ℝ) (D : ℝ)
    (z:ShootingFullParams×ShotPaths)
    (hI : ContDiffAt ℝ (⊤:ℕ∞) I z.1) (hb:center z.1.1≠0)
    (hm:∀ v,shotCMMden z v≠0) (hg:∀ v,shotCMGden z v≠0) :
    ContDiffAt ℝ (⊤:ℕ∞) (shootingPicardMap I D) z := by
  have hi := hI.comp z (show ContDiffAt ℝ (⊤:ℕ∞) (fun w:ShootingFullParams×ShotPaths=>w.1) z by fun_prop)
  have hix : ContDiffAt ℝ (⊤:ℕ∞) (fun w:ShootingFullParams×ShotPaths=>ContinuousMap.const SmoothUnitInterval (I w.1).1) z :=
    continuous_map_const_lift_smooth _ _ hi.fst
  have him : ContDiffAt ℝ (⊤:ℕ∞) (fun w:ShootingFullParams×ShotPaths=>ContinuousMap.const SmoothUnitInterval (I w.1).2) z :=
    continuous_map_const_lift_smooth _ _ hi.snd
  have hf := shot_cm_lift_smooth z hb hm hg
  have hx := unitPrimitiveCLM.contDiff.contDiffAt.comp z hf.fst
  have hy := unitPrimitiveCLM.contDiff.contDiffAt.comp z hf.snd
  exact (hix.add (hx.const_smul D)).prodMk (him.add (hy.const_smul D))

end
end ViramelisIV
#print axioms ViramelisIV.shot_cm_denominators_on_box
#print axioms ViramelisIV.shooting_picard_map_smooth
