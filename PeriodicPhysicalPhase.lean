module
public import SlidePhysicalPath
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

def periodPhase (P t : ℝ) : ℝ := t-P*(⌊t/P⌋:ℤ)

theorem period_phase_mem (P t : ℝ) (hP : 0<P) : periodPhase P t∈Ico 0 P := by
  have h1 := Int.floor_le (t/P)
  have h2 := Int.lt_floor_add_one (t/P)
  have h1' := (le_div_iff₀ hP).mp h1
  have h2' := (div_lt_iff₀ hP).mp h2
  unfold periodPhase
  exact ⟨by linarith,by linarith⟩

theorem period_phase_eq_self (P t : ℝ) (hP : 0<P) (ht : t∈Ico 0 P) :
    periodPhase P t=t := by
  have h : ⌊t/P⌋=0 := Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hP.le,(div_lt_iff₀ hP).mpr (by simpa using ht.2)⟩
  unfold periodPhase
  rw [h,Int.cast_zero,mul_zero,sub_zero]

theorem period_phase_periodic (P : ℝ) (hP : 0<P) : ∀ t,periodPhase P (t+P)=periodPhase P t := by
  intro t
  unfold periodPhase
  rw [show (t+P)/P=t/P+1 by field_simp [hP.ne'],Int.floor_add_one,Int.cast_add,Int.cast_one]
  ring

theorem period_phase_right_local (P t : ℝ) (hP : 0<P) :
    ∀ᶠ u in 𝓝[>] t, periodPhase P u=u-P*(⌊t/P⌋:ℤ) := by
  let z:=⌊t/P⌋
  let U:=P*((z:ℝ)+1)
  have hlt : t<U := by
    have hh := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (t/P))
    unfold U z
    linarith
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with u htu huU
  have hz : ⌊u/P⌋=z := Int.floor_eq_iff.mpr ⟨
    (le_div_iff₀ hP).mpr (by
      have hh := (le_div_iff₀ hP).mp (Int.floor_le (t/P))
      unfold z
      linarith [show t<u from htu]),(div_lt_iff₀ hP).mpr (by change u<U at huU; unfold U at huU; linarith)⟩
  simp only [periodPhase,hz,z]

theorem periodic_extension_right_derivative (f : ℝ→ℝ) (P : ℝ) (hP : 0<P) (t v : ℝ)
    (hd : HasDerivWithinAt f v (Ioi (periodPhase P t)) (periodPhase P t)) :
    HasDerivWithinAt (fun u=>f (periodPhase P u)) v (Ioi t) t := by
  let z:= (⌊t/P⌋:ℤ)
  let g:=fun u:ℝ=>u-P*(z:ℝ)
  have hg : HasDerivAt g 1 t := (hasDerivAt_id t).sub_const _
  have hgt : g t=periodPhase P t := rfl
  have hmaps : MapsTo g (Ioi t) (Ioi (periodPhase P t)) := by
    intro u hu
    change t<u at hu
    rw [←hgt]
    change g t<g u
    unfold g
    linarith
  have hh := hd.comp_of_eq t hg.hasDerivWithinAt hmaps hgt
  simp only [mul_one] at hh
  have he : (fun u=>f (periodPhase P u))=ᶠ[𝓝[>] t] f∘g := by
    filter_upwards [period_phase_right_local P t hP] with u hu
    rw [Function.comp_apply,hu]
  exact hh.congr_of_eventuallyEq he (by simp [Function.comp_apply,hgt])

end
end ViramelisIV
#print axioms ViramelisIV.period_phase_mem
#print axioms ViramelisIV.period_phase_eq_self
#print axioms ViramelisIV.period_phase_periodic
#print axioms ViramelisIV.period_phase_right_local
#print axioms ViramelisIV.periodic_extension_right_derivative
