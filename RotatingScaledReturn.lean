module
public import RotatingFirstReturnTime

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem rotating_scaled_return (u v A B:ℝ→ℝ) (s a b lo hi L:ℝ)
    (ha:0<a) (hb:0<b) (hlo:0<lo) (hs:u s=0 ∧ v s<0)
    (hcu:Continuous u) (hcv:Continuous v)
    (hA:∀ t≥s, lo≤b/a*A t ∧ b/a*A t≤hi)
    (hB:∀ t≥s, lo≤a/b*B t ∧ a/b*B t≤hi)
    (hbound:∀ t≥s,|u t|≤L ∧ |v t|≤L)
    (hud:∀ t≥s,HasDerivAt u (A t*v t) t)
    (hvd:∀ t≥s,HasDerivAt v (-B t*u t) t) :
    ∃ T>s, u T=0 ∧ v T<0 ∧
      (∀ t∈Ioo s T, ¬ (u t=0 ∧ v t<0)) ∧
      lo*(T-s)≤2*Real.pi ∧ 2*Real.pi≤hi*(T-s) := by
  let x:=fun t=>b*u t
  let y:=fun t=>a*v t
  have hxd:∀ t≥s,HasDerivAt x (b/a*A t*y t) t := by
    intro t ht
    convert (hud t ht).const_mul b using 1
    unfold y
    field_simp [ha.ne']
  have hyd:∀ t≥s,HasDerivAt y (-(a/b*B t)*x t) t := by
    intro t ht
    convert (hvd t ht).const_mul a using 1
    unfold x
    field_simp [hb.ne']
  have hbound' : ∀ t≥s,|x t|≤max (b*L) (a*L) ∧ |y t|≤max (b*L) (a*L) := by
    intro t ht
    unfold x y
    simp only [abs_mul,abs_of_pos ha,abs_of_pos hb]
    exact ⟨le_trans (mul_le_mul_of_nonneg_left (hbound t ht).1 hb.le) (le_max_left _ _),
      le_trans (mul_le_mul_of_nonneg_left (hbound t ht).2 ha.le) (le_max_right _ _)⟩
  obtain ⟨T,hT,hxT,hyT,hfirst,hl,hh⟩:=rotating_first_return_time_bounds x y (fun t=>b/a*A t) (fun t=>a/b*B t)
    s lo hi (max (b*L) (a*L)) hlo ⟨by unfold x; rw [hs.1,mul_zero],mul_neg_of_pos_of_neg ha hs.2⟩
    (continuous_const.mul hcu) (continuous_const.mul hcv) hA hB hbound' hxd hyd
  have huT:u T=0 := (mul_eq_zero.mp hxT).resolve_left hb.ne'
  have hvT:v T<0 := (mul_neg_iff.mp hyT).resolve_right (by intro h; linarith [h.1]) |>.2
  refine ⟨T,hT,huT,hvT,?_,hl,hh⟩
  intro t ht hret
  exact hfirst t ht ⟨by unfold x; rw [hret.1,mul_zero],mul_neg_of_pos_of_neg ha hret.2⟩

end
end ViramelisIV
#print axioms ViramelisIV.rotating_scaled_return
