module
public import CriticalFrequencyTools
public import CriticalLowerPeriod

@[expose] public section


open Set Filter Metric
open scoped Topology
namespace ViramelisIV
noncomputable section

def criticalFrequency (b r k η:ℝ) : ℝ :=
  |r-b| * Real.sqrt (η*M r*X k)

theorem critical_frequency_scaled (b r k η:ℝ)
    (hr:0<r ∧ r<1) (hk:0<k ∧ k<1) (hη:0<η) (hrb:r≠b) :
    0<criticalFrequency b r k η ∧
    Real.sqrt (|r-b| * X k)*Real.sqrt (|r-b| * η*M r)=criticalFrequency b r k η := by
  have hX:0<X k:=mul_pos hk.1 (sub_pos.mpr hk.2)
  have hM:0<M r:=mul_pos hr.1 (sub_pos.mpr hr.2)
  have hd:0 < |r-b|:=abs_pos.mpr (sub_ne_zero.mpr hrb)
  constructor
  · exact mul_pos hd (Real.sqrt_pos.2 (mul_pos (mul_pos hη hM) hX))
  · unfold criticalFrequency
    rw [show |r-b| * η*M r=|r-b| * (η*M r) by ring,Real.sqrt_mul hd.le,Real.sqrt_mul hd.le]
    rw [show η*M r*X k=X k*(η*M r) by ring,Real.sqrt_mul hX.le]
    have hsq:=Real.sq_sqrt hd.le
    calc
      Real.sqrt (|r-b|) * Real.sqrt (X k)*(Real.sqrt (|r-b|) * Real.sqrt (η*M r)) =
          (Real.sqrt (|r-b|))^2*(Real.sqrt (X k)*Real.sqrt (η*M r)) := by ring
      _ = |r-b| * (Real.sqrt (X k)*Real.sqrt (η*M r)) := by rw [hsq]

theorem critical_period_small_energy (b r H c k η ε:ℝ)
    (hb:0<b ∧ b<1) (hr:0<r ∧ r<1) (hrb:r≠b)
    (hk:0<k ∧ k<1) (hη:0<η) (hd:1/2-k*b=0) (hf:activeF b H c r=0)
    (he:0<ε) :
    ∃ δ>0,∀ (x m:ℝ→ℝ) (s z:ℝ),
      x s=k → m s=z → (if b<r then r<z else z<r) →
      activeEnergy b r k η (x s) (m s)<δ →
      (∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1) ∧ ((b<r ∧ b<m t) ∨ (r<b ∧ m t<b))) →
      (∀ t≥s,HasDerivAt x (activeXVel b H c (x t) (m t)) t) →
      (∀ t≥s,HasDerivAt m (activeMVel b η k (x t) (m t)) t) →
      Continuous x → Continuous m →
      ∃ T>s,x T=x s ∧ m T=m s ∧
        (∀ t∈Ioo s T, ¬ (x t=x s ∧ m t=m s)) ∧
        |(T-s)-2*Real.pi/criticalFrequency b r k η|<ε := by
  let σ:ℝ:=if b<r then 1 else -1
  have hσ:σ*(r-b)=|r-b| := by
    rcases lt_or_gt_of_ne hrb with h|h
    · have hnot:¬b<r:=not_lt.mpr h.le
      simp [σ,hnot,abs_of_neg (sub_neg.mpr h)]
    · simp [σ,h,abs_of_pos (sub_pos.mpr h)]
  have hs2:σ*σ=1 := by unfold σ; split <;> norm_num
  have hσabs:|σ|=1 := by unfold σ; split <;> norm_num
  let a₀:=|r-b| * X k
  let b₀:=|r-b| * η*M r
  have ha₀:0<a₀:=mul_pos (abs_pos.mpr (sub_ne_zero.mpr hrb)) (mul_pos hk.1 (sub_pos.mpr hk.2))
  have hb₀:0<b₀:=mul_pos (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hrb)) hη) (mul_pos hr.1 (sub_pos.mpr hr.2))
  let a:=Real.sqrt a₀
  let bb:=Real.sqrt b₀
  let ω:=criticalFrequency b r k η
  have ha:0<a:=Real.sqrt_pos.2 ha₀
  have hbb:0<bb:=Real.sqrt_pos.2 hb₀
  obtain ⟨hw,hfreq⟩:=critical_frequency_scaled b r k η hr hk hη hrb
  have hfscale:=critical_scaled_freq a₀ b₀ ha₀ hb₀
  have hω:a*bb=ω := hfreq
  obtain ⟨d,hdtol,dP⟩:=angular_frequency_tolerance ω ε hw he
  let AF:=fun p:ℝ×ℝ=>bb/a*(σ*X p.1*(p.2+r-2*b)/2)
  let BF:=fun p:ℝ×ℝ=>a/bb*(σ*η*M p.2*(p.2-b))
  have hAF:AF (k,r)=ω := by
    unfold AF
    rw [show σ*X k*(r+r-2*b)/2= a₀ by unfold a₀; rw [←hσ]; ring]
    exact hfscale.1.trans hω
  have hBF:BF (k,r)=ω := by
    unfold BF
    rw [show σ*η*M r*(r-b)=b₀ by unfold b₀; rw [←hσ]; ring]
    exact hfscale.2.trans hω
  obtain ⟨e,he',hc⟩:=continuous_coeff_pair_near AF BF k r ω d
    (by unfold AF X; fun_prop) (by unfold BF M; fun_prop) hAF hBF hdtol.1
  have hshr:∃ δ>0,∀ x∈Ioo (0:ℝ) 1,∀ m, (0<m ∧ m<1) ∧ ((b<r ∧ b<m) ∨ (r<b ∧ m<b)) →
      activeEnergy b r k η x m<δ → |x-k|<e ∧ |m-r|<e := by
    rcases lt_or_gt_of_ne hrb with hl|hu
    · obtain ⟨δ,hδ,hh⟩:=critical_energy_lower_shrinks b r k η e hb ⟨hr.1,hl⟩ hk hη he'
      refine ⟨δ,hδ,?_⟩
      intro x hx m hm he
      rcases hm.2 with hm'|hm'
      · linarith [hm'.1]
      · exact hh x hx m ⟨hm.1.1,hm'.2⟩ he
    · obtain ⟨δ,hδ,hh⟩:=critical_energy_upper_shrinks b r k η e hb ⟨hu,hr.2⟩ hk hη he'
      refine ⟨δ,hδ,?_⟩
      intro x hx m hm he
      rcases hm.2 with hm'|hm'
      · exact hh x hx m ⟨hm'.2,hm.1.2⟩ he
      · linarith [hm'.1]
  obtain ⟨δ,hδ,hshr⟩:=hshr
  refine ⟨δ,hδ,?_⟩
  intro x m s z hxs hms hz hE hstate hxd hmd hcx hcm
  have hEeq:∀ t≥s,activeEnergy b r k η (x t) (m t)=activeEnergy b r k η (x s) (m s) := by
    intro t ht
    rcases ht.eq_or_lt with h|h
    · rw [←h]
    · exact active_critical_energy_constant x m s t b H c k η r hb hη hd hf h
        (fun u hu=>by
          have hst:=hstate u hu.1
          have hmb:m u≠b := by rcases hst.2.2 with hh|hh <;> linarith [hh.2]
          exact ⟨hst.1,hst.2.1,hmb⟩)
        (fun u hu=>hxd u hu.1) (fun u hu=>hmd u hu.1)
  let u:=fun t=>x t-k
  let v:=fun t=>σ*(r-m t)
  let A:=fun t=>σ*X (x t)*(m t+r-2*b)/2
  let B:=fun t=>σ*η*M (m t)*(m t-b)
  have huv: u s=0 ∧ v s<0 := by
    unfold u v
    rw [hxs,hms,sub_self]
    constructor
    · rfl
    · by_cases h:b<r
      · have hz':r<z:=by simpa [h] using hz
        simpa [σ,h] using sub_neg.mpr hz'
      · have hz':z<r:=by simpa [h] using hz
        simpa [σ,h] using neg_neg_of_pos (sub_pos.mpr hz')
  have hud:∀ t≥s,HasDerivAt u (A t*v t) t := by
    intro t ht
    convert (hxd t ht).sub_const k using 1
    unfold A v activeXVel activeF at *
    have hh:=congrArg (fun w:ℝ=>X (x t)*w) hf
    calc
      σ*X (x t)*(m t+r-2*b)/2*(σ*(r-m t)) =
        (σ*σ)*(X (x t)*(m t+r-2*b)/2*(r-m t)) := by ring
      _ = X (x t)*(H-(m t-b)^2/2-c)-X (x t)*(H-(r-b)^2/2-c) := by rw [hs2]; ring
      _ = X (x t)*(H-(m t-b)^2/2-c) := by linarith
  have hvd:∀ t≥s,HasDerivAt v (-B t*u t) t := by
    intro t ht
    convert ((hmd t ht).const_sub r).const_mul σ using 1
    unfold B u activeMVel activeB
    have hh:=congrArg (fun w:ℝ=>σ*η*M (m t)*w) hd
    linarith only [hh,show -(σ*η*M (m t)*(m t-b))*(x t-k)=
      σ*(-(η*M (m t)*(1/2-k*m t+x t*(m t-b))))+σ*η*M (m t)*(1/2-k*b) by ring]
  have hnear:∀ t≥s, |x t-k|<e ∧ |m t-r|<e := by
    intro t ht
    apply hshr (x t) (hstate t ht).1 (m t) (hstate t ht).2
    rw [hEeq t ht]; exact hE
  have hA:∀ t≥s,ω-d≤bb/a*A t ∧ bb/a*A t≤ω+d := by
    intro t ht
    exact (hc (x t) (m t) (hnear t ht).1 (hnear t ht).2).1
  have hB:∀ t≥s,ω-d≤a/bb*B t ∧ a/bb*B t≤ω+d := by
    intro t ht
    exact (hc (x t) (m t) (hnear t ht).1 (hnear t ht).2).2
  have hbound:∀ t≥s,|u t|≤1 ∧ |v t|≤1 := by
    intro t ht
    unfold u v
    rw [abs_mul,hσabs,one_mul,abs_le,abs_le]
    have hh:=hstate t ht
    exact ⟨⟨by linarith [hh.1.1,hk.2],by linarith [hh.1.2,hk.1]⟩,⟨by linarith [hh.2.1.2,hr.1],by linarith [hh.2.1.1,hr.2]⟩⟩
  obtain ⟨T,ht,hut,hvt,hfirst,hlo,hhi⟩:=rotating_scaled_return u v A B s a bb (ω-d) (ω+d) 1
    ha hbb (sub_pos.mpr hdtol.2) huv (hcx.sub continuous_const)
    (continuous_const.mul (continuous_const.sub hcm)) hA hB hbound hud hvd
  have hxT:x T=k := by unfold u at hut; linarith
  have heq:=hEeq T ht.le
  rw [hxT,hxs,hms,activeEnergy,activeEnergy,entropy_self_zero] at heq
  have hpot:stripPotential b r η (m T)=stripPotential b r η z := by linarith
  have hmT:m T=z := by
    rcases lt_or_gt_of_ne hrb with hl|hu
    · have hn:¬ b<r:=not_lt.mpr hl.le
      have hz':z<r := by simpa [hn] using hz
      have ht':m T<r := by unfold v σ at hvt; simp [hn] at hvt; linarith
      exact (strip_potential_strict_anti_lower b r η hb hη ⟨hr.1,hl⟩).injOn
        ⟨(hstate T ht.le).2.1.1,ht'⟩ ⟨by rw [←hms]; exact (hstate s le_rfl).2.1.1,hz'⟩ hpot
    · have hz':r<z := by simpa [hu] using hz
      have ht':r<m T := by unfold v σ at hvt; simp [hu] at hvt; linarith
      exact (strip_potential_strict_mono_right_of_root b r η hb hη ⟨hu,hr.2⟩).injOn
        ⟨ht',(hstate T ht.le).2.1.2⟩ ⟨hz',by rw [←hms]; exact (hstate s le_rfl).2.1.2⟩ hpot
  refine ⟨T,ht,hxT.trans hxs.symm,hmT.trans hms.symm,?_,dP (T-s) hlo hhi⟩
  intro t ht' hreturn
  exact hfirst t ht' ⟨by unfold u; rw [hreturn.1,hxs,sub_self],by unfold v; rw [hreturn.2]; exact huv.2⟩

end
end ViramelisIV
#print axioms ViramelisIV.critical_frequency_scaled
#print axioms ViramelisIV.critical_period_small_energy
