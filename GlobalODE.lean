module
public import Mathlib.Analysis.ODE.ExistUnique
public import ShootingTrappedConnection

@[expose] public section


open Set Filter Metric
open scoped Topology NNReal
namespace ViramelisIV
noncomputable section

theorem bounded_lipschitz_ode_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E→E) (z : E) (K L : ℝ≥0)
    (hLip : LipschitzWith K F) (hBound : ∀ y, ‖F y‖≤(L:ℝ)) (T : ℝ≥0) (_hT : 0<T) :
    ∃ f : ℝ→E, f 0=z ∧ ∀ t∈Ioo (-(T:ℝ)) (T:ℝ),HasDerivAt f (F (f t)) t := by
  let t0 : Icc (-(T:ℝ)) (T:ℝ) := ⟨0,by exact ⟨neg_nonpos.mpr T.coe_nonneg,T.coe_nonneg⟩⟩
  let a : ℝ≥0 := L*T
  have hp : IsPicardLindelof (fun _ y=>F y) t0 z a 0 L K := by
    constructor
    · intro t ht; exact hLip.lipschitzOnWith
    · intro y hy; exact continuous_const.continuousOn
    · intro t ht y hy; exact hBound y
    · simp [t0,a]
  obtain ⟨f,hf0,hfd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt (x:=z) (mem_closedBall_self le_rfl)
  refine ⟨f,hf0,?_⟩
  intro t ht
  exact (hfd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem bounded_lipschitz_ode_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E→E) (z : E) (K L : ℝ≥0)
    (hLip : LipschitzWith K F) (hBound : ∀ y, ‖F y‖≤(L:ℝ)) :
    ∃ f : ℝ→E, f 0=z ∧ ∀ t,HasDerivAt f (F (f t)) t := by
  let T:=fun n : ℕ=>(n:ℝ≥0)+1
  have hT (n : ℕ) : 0<T n := by unfold T; positivity
  have ex (n : ℕ) := bounded_lipschitz_ode_finite F z K L hLip hBound (T n) (hT n)
  choose f hf using ex
  let N:=fun t : ℝ=>Classical.choose (exists_nat_gt |t|)
  have hN (t : ℝ) : |t|<(N t:ℝ) := Classical.choose_spec (exists_nat_gt |t|)
  have hmem (t : ℝ) : t∈Ioo (-(T (N t):ℝ)) (T (N t):ℝ) := by
    have hh := abs_lt.mp (hN t)
    have hT' : (T (N t):ℝ)=(N t:ℝ)+1 := by simp [T]
    rw [hT']
    constructor <;> linarith [hh.1,hh.2]
  let g:=fun t=>f (N t) t
  refine ⟨g,(hf (N 0)).1,?_⟩
  intro t
  let n:=N t
  have ht : t∈Ioo (-(T n:ℝ)) (T n:ℝ) := hmem t
  have hloc : g =ᶠ[𝓝 t] f n := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    let j:=N u
    let a:=max (-(T n:ℝ)) (-(T j:ℝ))
    let b:=min (T n:ℝ) (T j:ℝ)
    have hn0 : 0<(T n:ℝ) := hT n
    have hj0 : 0<(T j:ℝ) := hT j
    have h0 : (0:ℝ)∈Ioo a b := ⟨max_lt (by linarith) (by linarith),lt_min hn0 hj0⟩
    have hI : Ioo a b ⊆ Ioo (-(T n:ℝ)) (T n:ℝ) := fun v hv=>⟨lt_of_le_of_lt (le_max_left _ _) hv.1,lt_of_lt_of_le hv.2 (min_le_left _ _)⟩
    have hJ : Ioo a b ⊆ Ioo (-(T j:ℝ)) (T j:ℝ) := fun v hv=>⟨lt_of_le_of_lt (le_max_right _ _) hv.1,lt_of_lt_of_le hv.2 (min_le_right _ _)⟩
    have hj := hmem u
    have hu' : u∈Ioo a b := ⟨max_lt hu.1 hj.1,lt_min hu.2 hj.2⟩
    have hEq : EqOn (f j) (f n) (Ioo a b) := ODE_solution_unique_of_mem_Ioo
      (v:=fun _ y=>F y) (s:=fun _=>univ) (K:=K) (fun _ _=>hLip.lipschitzOnWith) h0
      (fun v hv=>⟨(hf j).2 v (hJ hv),mem_univ _⟩) (fun v hv=>⟨(hf n).2 v (hI hv),mem_univ _⟩)
      ((hf j).1.trans (hf n).1.symm)
    exact hEq hu'
  have hg := ((hf n).2 t ht).congr_of_eventuallyEq hloc
  exact hg

end
end ViramelisIV
#print axioms ViramelisIV.bounded_lipschitz_ode_finite
#print axioms ViramelisIV.bounded_lipschitz_ode_global
