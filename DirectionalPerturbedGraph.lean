module
public import LocalPhysicalGraph
public import SaddleActualRhs

@[expose] public section


open Set Filter
open scoped Topology
namespace ViramelisIV
noncomputable section

theorem directional_perturbed_graph_valid (Y : ℝ→ℝ→ℝ) (ell : ℝ→ℝ) (a b l H c k η κ χ ε ρ L U : ℝ)
    (hb : 0<b ∧ b<1) (hl : 0<l ∧ l<shootingN a k ∧ shootingN a k<b)
    (hab : 2*b=1+a) (hk : k<1) (hη : 0<η) (hell : ContinuousAt ell 0) (hell0 : ell 0=l)
    (hf : ∃ R>0,∀ p,|p|<R → activeF b H (c+χ*p) (ell p)=0)
    (hε : 0<ε ∧ ε<1) (hρ : 0<ρ) (hL : 0<L) (hU : L≤U)
    (hYb : ∀ p∈Icc (-ρ) ρ,∀ t≤0,Y p t∈Icc L U)
    (hY : ∀ p,|p|<ρ → ∀ t<0,HasDerivAt (Y p)
      (saddleFamilyField a b H c k η κ χ (p,ε*Real.exp t,Y p t)) t) :
    let d:=min ε ((shootingN a k-l)/(2*U))
    0<d ∧ ∃ δ>0,∀ p,|p|<δ →
      let n:=shootingN a (k+κ*p)
      let G:=fun u=>n-u*Y p (Real.log (u/ε))
      Tendsto G (𝓝[>] 0) (𝓝 n) ∧
      ∀ u∈Ioo 0 d,ell p<G u ∧ G u<n ∧ HasDerivAt G
      (-(shootingF b (k+κ*p) (G u)-(1-u))/(X (1-u)*shootingG b H (c+χ*p) η (G u))) u := by
  dsimp only
  let n0:=shootingN a k
  let n:=fun p=>shootingN a (k+κ*p)
  let d:=min ε ((n0-l)/(2*U))
  have hU0 : 0<U := lt_of_lt_of_le hL hU
  have hd : 0<d := lt_min hε.1 (div_pos (sub_pos.mpr hl.2.1) (by positivity))
  have hdε : d≤ε := min_le_left _ _
  have hd1 : d<1 := lt_of_le_of_lt hdε hε.2
  have hdn : d≤(n0-l)/(2*U) := min_le_right _ _
  have hn0 : n 0=n0 := by simp [n,n0]
  have hnc : ContinuousAt n 0 := by simpa only using (shooting_N_directional_derivative a k κ hk).continuousAt
  have he1 : ∀ᶠ p : ℝ in 𝓝 0,(3*n0+l)/4<n p := continuousAt_const.eventually_lt hnc (by rw [hn0]; linarith [hl.2.1])
  have he4 : ∀ᶠ p : ℝ in 𝓝 0,ell p<(n0+3*l)/4 := hell.eventually_lt continuousAt_const (by rw [hell0]; linarith [hl.2.1])
  have he5 : ∀ᶠ p : ℝ in 𝓝 0,0<ell p := continuousAt_const.eventually_lt hell (by rw [hell0]; exact hl.1)
  have he2 : ∀ᶠ p : ℝ in 𝓝 0,n p<b := hnc.eventually_lt continuousAt_const (by rw [hn0]; exact hl.2.2)
  have he3 : ∀ᶠ p : ℝ in 𝓝 0,k+κ*p<1 := by
    have hh : ContinuousAt (fun p:ℝ=>k+κ*p) 0 := by fun_prop
    exact hh.eventually_lt continuousAt_const (by simpa using hk)
  obtain ⟨r,hr,hrB⟩ := Metric.eventually_nhds_iff.mp (he1.and (he2.and (he3.and (he4.and he5))))
  obtain ⟨R,hR,hf'⟩ := hf
  let δ:=min r (min ρ R)
  refine ⟨hd,δ,lt_min hr (lt_min hρ hR),?_⟩
  intro p hp
  have hpρ : |p|<ρ := lt_of_lt_of_le hp (le_trans (min_le_right _ _) (min_le_left _ _))
  have hpr : dist p 0<r := by rw [Real.dist_eq,sub_zero]; exact lt_of_lt_of_le hp (min_le_left _ _)
  obtain ⟨hnl,hnb,hkp,hEll,hEll0⟩ := hrB hpr
  let G:=fun u=>n p-u*Y p (Real.log (u/ε))
  have hYp : ∀ t<0,Y p t∈Icc L U ∧ HasDerivAt (Y p)
      (saddleRegularField b (n p) H (c+χ*p) (k+κ*p) η (ε*Real.exp t) (Y p t)) t := by
    intro t ht
    refine ⟨hYb p (Ioo_subset_Icc_self (abs_lt.mp hpρ)) t ht.le,?_⟩
    simpa [saddleFamilyField,n] using hY p hpρ t ht
  have hGeom (u : ℝ) (hu : u∈Ioo 0 d) : ell p<G u ∧ G u<n p := by
    have ht : Real.log (u/ε)<0 := Real.log_neg (div_pos hu.1 hε.1)
      ((div_lt_iff₀ hε.1).mpr (by simpa using lt_of_lt_of_le hu.2 hdε))
    have hYt := (hYp _ ht).1
    have h1 : u*Y p (Real.log (u/ε))≤u*U := mul_le_mul_of_nonneg_left hYt.2 hu.1.le
    have h2 : u*U<(n0-l)/2 := by
      have hh := (lt_div_iff₀ (show 0<2*U by positivity)).mp (lt_of_lt_of_le hu.2 hdn)
      linarith
    refine ⟨by unfold G; linarith,?_⟩
    unfold G
    exact sub_lt_self _ (mul_pos hu.1 (lt_of_lt_of_le hL hYt.1))
  have hFn : shootingF b (k+κ*p) (n p)=1 := shooting_N_nullcline_exact a b (k+κ*p) hb.1 hkp hab hnb
  obtain ⟨hD,hlim⟩ := local_physical_graph_of_ancient (Y p) b (n p) H (c+χ*p) (k+κ*p) η ε d L U
    hε.1 ⟨hd,hdε,hd1⟩ hnb hFn hL hU hYp
    (fun u hu=>by
      have h := hGeom u hu
      exact ⟨(shooting_g_sign b H (c+χ*p) η (G u) (ell p) hb hη ⟨lt_trans hEll0 h.1,lt_trans h.2 hnb⟩
        ⟨hEll0,lt_trans h.1 (lt_trans h.2 hnb)⟩ (hf' p (lt_of_lt_of_le hp (le_trans (min_le_right _ _) (min_le_right _ _))))).2.1.mpr h.1,lt_trans h.2 hnb⟩)
  refine ⟨hlim,?_⟩
  intro u hu
  exact ⟨(hGeom u hu).1,(hD u hu).1,(hD u hu).2⟩

end
end ViramelisIV
#print axioms ViramelisIV.directional_perturbed_graph_valid