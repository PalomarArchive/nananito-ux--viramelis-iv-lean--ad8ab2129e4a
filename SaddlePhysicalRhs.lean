module
public import SaddleParameterBox
public import ShootingFamilyCoordinates

@[expose] public section


namespace ViramelisIV
noncomputable section

theorem saddle_regular_physical_rhs (b n H c k η u y : ℝ)
    (hu : 0<u ∧ u<1) (hn : n<b) (hm : n-u*y<b)
    (hFn : shootingF b k n=1) (hg : shootingG b H c η (n-u*y)≠0) :
    saddleRegularField b n H c k η u y =
      (shootingF b k (n-u*y)-(1-u))/(X (1-u)*shootingG b H c η (n-u*y))-y := by
  have hs := shootingF_secant_exact b k n (n-u*y) hn.ne hm.ne
  rw [hFn] at hs
  unfold saddleRegularField saddleNumerator saddleDenominator X
  have h1 : 1-u≠0 := sub_ne_zero.mpr hu.2.ne'
  field_simp [hu.1.ne',h1,hg]
  nlinarith only [hs]

theorem shooting_N_nullcline_exact (a b k : ℝ) (hb : 0<b) (hk : k<1)
    (hab : 2*b=1+a) (hn : shootingN a k<b) : shootingF b k (shootingN a k)=1 := by
  have hk0 : 1-k≠0 := sub_ne_zero.mpr hk.ne'
  have hn0 : b-shootingN a k≠0 := sub_ne_zero.mpr hn.ne'
  unfold shootingF shootingH
  field_simp [hb.ne',hn0]
  unfold shootingN
  field_simp [hk0]
  have ha : a=2*b-1 := by linarith
  rw [ha]
  ring

theorem saddle_family_physical_rhs (a b H c k η κ χ p u y : ℝ)
    (hu : 0<u ∧ u<1) (hb : 0<b) (hab : 2*b=1+a)
    (hk : k+κ*p<1) (hn : shootingN a (k+κ*p)<b)
    (hm : shootingN a (k+κ*p)-u*y<b)
    (hg : shootingG b H (c+χ*p) η (shootingN a (k+κ*p)-u*y)≠0) :
    saddleFamilyField a b H c k η κ χ (p,u,y)=
      (shootingF b (k+κ*p) (shootingN a (k+κ*p)-u*y)-(1-u))/
      (X (1-u)*shootingG b H (c+χ*p) η (shootingN a (k+κ*p)-u*y))-y := by
  exact saddle_regular_physical_rhs b (shootingN a (k+κ*p)) H (c+χ*p) (k+κ*p) η u y hu hn hm
    (shooting_N_nullcline_exact a b (k+κ*p) hb hk hab hn) hg

end
end ViramelisIV
#print axioms ViramelisIV.saddle_regular_physical_rhs
#print axioms ViramelisIV.shooting_N_nullcline_exact
#print axioms ViramelisIV.saddle_family_physical_rhs
