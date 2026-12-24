module
public import DecisionFinite
public import SocialGame
public import EscalationNash
public import OptionSharp
public import MeasureGridPhysical
public import ObservableLawComplete
public import GhostSupremum
public import PerfectRegimes
public import CriticalTheorem
public import ParityError
public import CoordinationClassification
public import CriticalParameterLimit
public import ArticleCriticalDerivative
public import ACAttractingCycle
public import ACLowerCycleOrOther
public import ACUpperAttracting
public import ACLowerAttractingComplete
public import ArticleJointCriticalSmooth
public import CriticalSmallPeriodExists
public import MeasureRestorationEnvelope
public import MeasureExtensions
public import OptionComponents
public import DepthCutoff
public import ParityFull
public import DemandProjection
public import DynamicsLogitLimit
public import PerfectSignalLimits
public import ACBelowThresholdClassify
public import ArticleACHighCost
public import ArticleACEqualHeight
public import CriticalCostContinuousPrep
public import ACLowKStrictCrossing
public import ACHighKStrictCrossing
public import MeasureGridGlobal
public import SlidingCycleUnique

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators Topology ENNReal
noncomputable section
-- Statement binders retain names for comparison; proofs apply the audited theorem verbatim.
set_option linter.unusedVariables false
/-! Exact statements proved by the audited development. The non-recursive model definitions below are independently repeated for exact structural comparison; the wrappers use the original proofs by definitional equality, with explicit population integrability premises and an additional phase-agreement proof for local cycle capture. The original finite query model is retained unchanged. -/
namespace PalomarModel
/-- Bayes-optimal equally likely binary-state decoding accuracy from the two conditional observation rows. -/
def accuracy (p q t0 t1 : ℝ) : ℝ :=
  (max t0 (1-p-q+t1) + max (p-t0) (q-t1) +
    max (q-t0) (p-t1) + max (1-p-q+t0) t1) / 2

/-- Onset a of strictly advantageous private information before costs. -/
def leftThreshold (q : ℝ) : ℝ := 2*(1-q)

/-- Center b of the linked access-gain parabola. -/
def center (q : ℝ) : ℝ := 3/2-q

/-- Maximum linked access-gain parabola H before costs. -/
def height (q : ℝ) : ℝ := (q-1/2)^2/2

/-- Four observation probabilities conditional on state zero. -/
def conditionalRow0 (p q t : ℝ) : Fin 4 → ℝ :=
  ![t, p-t, q-t, 1-p-q+t]

/-- Four observation probabilities conditional on state one. -/
def conditionalRow1 (p q t : ℝ) : Fin 4 → ℝ :=
  ![1-p-q+t, q-t, p-t, t]

/-- Average correctness of a binary decision rule on the four observation pairs. -/
def decoderAccuracy (p q t0 t1 : ℝ) (rule : Fin 4 → Bool) : ℝ :=
  (∑ i, if rule i then conditionalRow1 p q t1 i else conditionalRow0 p q t0 i)/2

/-- Replicator factor for verification frequency. -/
def X (x : ℝ) : ℝ := x*(1-x)

/-- Replicator factor for manipulation intensity. -/
def M (m : ℝ) : ℝ := m*(1-m)

/-- Net selection payoff on the active quadratic branch. -/
def activeF (b H c m : ℝ) : ℝ := H-(m-b)^2/2-c

/-- Normal adaptation field on the active-information branch. -/
def activeB (b k x m : ℝ) : ℝ := 1/2-k*m+x*(m-b)

/-- Normal adaptation field on the inactive-information branch. -/
def inactiveB (k m : ℝ) : ℝ := 1/2-k*m

/-- Verification frequency at which the active normal field vanishes off the center. -/
def nullcline (b k m : ℝ) : ℝ := (k*m-1/2)/(m-b)

/-- Lower zero of the active selection payoff. -/
def rootL (q c : ℝ) : ℝ := center q-Real.sqrt (2*(height q-c))

/-- Upper zero of the active selection payoff. -/
def rootU (q c : ℝ) : ℝ := center q+Real.sqrt (2*(height q-c))

/-- Accuracy of the rule that retains the first cue at agreement and uses the more likely state at disagreement. -/
def restrictedDisagreeAccuracy (h0 h1 : ℝ) : ℝ :=
  ((1-h0)/2+(1-h1)/2+max h0 h1)/2

/-- Incremental fitness for a bundle of complementary traits at assortment rho and frequency z. -/
def bundledPayoff (γ cx cy ρ z : ℝ) : ℝ :=
  2*γ*(ρ+(1-ρ)*z)-cx-cy

/-- Decoding loss for public sender depth and listener query budget. -/
def loss (p eps : ℝ) (d r : ℕ) : ℝ :=
  if d=0 then 0 else if d ≤ r then eps else p

/-- Sender payoff equals decoding loss less depth cost. -/
def senderPayoff (p eps α : ℝ) (d r : ℕ) : ℝ :=
  loss p eps d r-α*d

/-- Listener payoff equals correctness less query cost. -/
def listenerPayoff (p eps β : ℝ) (d r : ℕ) : ℝ :=
  1-loss p eps d r-β*r

/-- Restricted-access purchase probability in fee-ceiling units. -/
def effortDemand (g s : ℝ) : ℝ := max 0 (g-s)

/-- Restored-access purchase probability in fee-ceiling units, with the gross gain quadrupled. -/
def restoredDemand (g s : ℝ) : ℝ := min 1 (max 0 (4*g-s))

/-- Piecewise-linear sharp lower bound for restored-access demand. -/
def restorationBound (d : ℝ) : ℝ := max ((16/7)*d) (4*d-3/8)

/-- Positive part of a centered quadratic surplus, representing optional verification. -/
def optionValue (b h m : ℝ) : ℝ := max 0 (h-(m-b)^2/2)

/-- Nonnegative normalized finite probability weights. -/
def probabilityVector {A : Type*} [Fintype A] (w : A → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1

/-- Expected payoff of a pure first-player action against a mixed second player. -/
def rowValue {A B : Type*} [Fintype B] (W : A → B → ℝ)
    (v : B → ℝ) (a : A) : ℝ := ∑ b, v b * W a b

/-- Expected payoff of a pure second-player action against a mixed first player. -/
def colValue {A B : Type*} [Fintype A] (W : A → B → ℝ)
    (u : A → ℝ) (b : B) : ℝ := ∑ a, u a * W a b

/-- Expected payoff under the product of two finite mixed strategies. -/
def gameValue {A B : Type*} [Fintype A] [Fintype B] (W : A → B → ℝ)
    (u : A → ℝ) (v : B → ℝ) : ℝ := ∑ a, u a * rowValue W v a

/-- Weights supported on positive levels, with distinguished level carrying excess mass. -/
def levelWeights (n : ℕ) (k : Fin (n+2)) (q : ℝ) (i : Fin (n+2)) : ℝ :=
  (if i=0 then 0 else q) + if i=k then 1-(n+1)*q else 0

theorem dWeightsIndex (n : ℕ) : 1 < n+2 := Nat.succ_lt_succ (Nat.zero_lt_succ n)
theorem rWeightsIndex (n : ℕ) : n+1 < n+2 := Nat.lt_succ_self (n+1)

/-- Proposed sender distribution at the finite escalation equilibrium. -/
def dWeights (n : ℕ) (p eps β : ℝ) : Fin (n+2) → ℝ :=
  levelWeights n ⟨1,dWeightsIndex n⟩ (β/(p-eps))

/-- Proposed listener distribution at the finite escalation equilibrium. -/
def rWeights (n : ℕ) (p eps α : ℝ) : Fin (n+2) → ℝ :=
  levelWeights n ⟨n+1,rWeightsIndex n⟩ (α/(p-eps))

/-- Sender payoff matrix for levels 0 through n+1. -/
def senderMatrix (n : ℕ) (p eps α : ℝ) (d r : Fin (n+2)) : ℝ :=
  senderPayoff p eps α d.val r.val

/-- Listener payoff matrix for levels 0 through n+1. -/
def listenerMatrix (n : ℕ) (p eps β : ℝ) (d r : Fin (n+2)) : ℝ :=
  listenerPayoff p eps β d.val r.val

/-- Both mixed weights are probability distributions and neither pure deviation improves payoff. -/
def mixedNash {A B : Type*} [Fintype A] [Fintype B] (U V : A → B → ℝ)
    (u : A → ℝ) (v : B → ℝ) : Prop :=
  probabilityVector u ∧ probabilityVector v ∧
  (∀ a, rowValue U v a ≤ gameValue U u v) ∧
  (∀ b, colValue V u b ≤ gameValue V u v)

/-- Depth-i detectable benefit with geometric decay. -/
def geometricBenefit (δ θ : ℝ) (i : ℕ) : ℝ := δ*θ^(i-1)

/-- Depth-dependent decoding loss in the local escalation model. -/
def variableLoss (p : ℝ) (Δ : ℕ → ℝ) (d r : ℕ) : ℝ :=
  if d=0 then 0 else if d ≤ r then p-Δ d else p

/-- Sender payoff with cumulative depth costs and depth-dependent loss. -/
def variableSender (p : ℝ) (Δ : ℕ → ℝ) (A : ℕ → ℝ) (d r : ℕ) : ℝ :=
  variableLoss p Δ d r - A d

/-- Listener payoff with cumulative query costs and depth-dependent loss. -/
def variableListener (p : ℝ) (Δ : ℕ → ℝ) (B : ℕ → ℝ) (d r : ℕ) : ℝ :=
  1-variableLoss p Δ d r - B r

/-- Strict optional-purchase indicator, with a fee charged independently of access success. -/
def demandIndicator (a c m ρ t : ℝ) : ℝ :=
  if c+t < ρ*max 0 (m-a)/2 then 1 else 0

/-- Strict threshold indicator for a linear type projection. -/
def projectedDemand (U V lam z : ℝ) : ℝ := if U+lam*V < z then 1 else 0

/-- Weighted sum of optional-verification surpluses. -/
def finiteOptionValue {I : Type*} [Fintype I] (w b h : I → ℝ) (m : ℝ) : ℝ :=
  ∑ i,w i*optionValue (b i) (h i) m

/-- Coefficient of log m in the integrated active-strip energy potential. -/
def potentialA (b r : ℝ) : ℝ := ((r-b)^2-b^2)/b

/-- Coefficient of minus log(1-m) in the integrated active-strip energy potential. -/
def potentialB (b r : ℝ) : ℝ := ((1-b)^2-(r-b)^2)/(1-b)

/-- Coefficient of log|m-b| in the integrated active-strip energy potential. -/
def potentialC (b r : ℝ) : ℝ := -(r-b)^2/(b*(1-b))

/-- Ratio m/(b-m) in rescaled shooting time. -/
def shootingH (b m : ℝ) : ℝ := m/(b-m)

/-- Active normal nullcline expressed using the shooting ratio. -/
def shootingF (b k m : ℝ) : ℝ := 1/(2*b)+(1/(2*b)-k)*shootingH b m

/-- Binary relative entropy D(p||x) written as a difference of logarithms. -/
def binaryEntropyGap (p x : ℝ) : ℝ :=
  p*Real.log p+(1-p)*Real.log (1-p)-p*Real.log x-(1-p)*Real.log (1-x)

/-- Logarithmic primitive of the active-strip potential derivative; real log uses absolute value. -/
def stripPotential (b r η m : ℝ) : ℝ :=
  (potentialA b r * Real.log m - potentialB b r * Real.log (1-m) +
    potentialC b r * Real.log (m-b))/(2*η)

/-- Relative entropy plus potential difference from its root. -/
def activeEnergy (b r p η : ℝ) (x m : ℝ) : ℝ :=
  binaryEntropyGap p x + stripPotential b r η m-stripPotential b r η r

/-- Lebesgue length of fees in [0,T] strictly below the surplus. -/
def uniformFeeArea (T w : ℝ) : ℝ :=
  (volume (Icc 0 T ∩ Iio w)).toReal

/-- Fraction of a uniform fee interval lying strictly below the surplus. -/
def uniformFeeRate (T w : ℝ) : ℝ := uniformFeeArea T w/T

/-- Integral of the optional-verification value over encounter types. -/
def measureOptionValue {I : Type*} [MeasurableSpace I] (μ : Measure I) (b h : I → ℝ) (m : ℝ) : ℝ :=
  ∫ i, optionValue (b i) (h i) m ∂μ

/-- Logit velocity in the desingularized shooting system. -/
def shootingG (b H c η m : ℝ) : ℝ := activeF b H c m/(η*M m*(b-m))

/-- Derivative of the rescaled nullcline in manipulation intensity. -/
def shootingSlope (b k m : ℝ) : ℝ := (1/(2*b)-k)*b/(b-m)^2

/-- Mass of types below a projection threshold, as real-valued measure. -/
def projectionCurve {I : Type*} [MeasurableSpace I] (μ : Measure I) (U V : I → ℝ)
    (lam z : ℝ) : ℝ := (μ {i | U i+lam*V i<z}).toReal

/-- Pushforward of the type law restricted to U<1, the responsive types. -/
def jointResponsiveLaw {I : Type*} [MeasurableSpace I] (μ : Measure I) (U V : I→ℝ) : Measure (ℝ×ℝ) :=
  Measure.map (fun i=>(U i,V i)) (μ.restrict {i | U i<1})

/-- The two-dimensional space of projected type coordinates. -/
abbrev GhostPlane := ℝ×ℝ

/-- Linear projection of a type pair for a specified access slope. -/
def ghostProjection (b : ℝ) (x : GhostPlane) := x.1+b*x.2

/-- Strict sublevel halfspace of the type projection. -/
def ghostHalfspace (lam z : ℝ) : Set GhostPlane :=
  {x | ghostProjection lam x<z}

/-- Open feasible type triangle 0<V<U<1. -/
def ghostTriangle : Set GhostPlane := {x | 0<x.2 ∧ x.2<x.1 ∧ x.1<1}

/-- A nonnegative smooth unit-mass Lebesgue density compactly supported inside the type triangle. -/
def SmoothTriangleDensity (f : GhostPlane→ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ x,0≤f x) ∧ Integrable f ∧ (∫ x,f x)=1 ∧
  ∃ K : Set GhostPlane, IsCompact K ∧ K⊆ghostTriangle ∧ ∀ x∉K,f x=0

/-- Absolute target-rate discrepancies between smooth populations matching all measured directions. -/
def smoothGapSet (star z : ℝ) (ls : List ℝ) : Set ℝ :=
  {d | ∃ p q : GhostPlane→ℝ, SmoothTriangleDensity p ∧ SmoothTriangleDensity q ∧
    (∀ lam∈ls, ∀ w : ℝ, (∫ x in ghostHalfspace lam w,p x)=(∫ x in ghostHalfspace lam w,q x)) ∧
    d=|(∫ x in ghostHalfspace star z,p x)-(∫ x in ghostHalfspace star z,q x)|}

/-- Verification-frequency derivative for a perfect private signal. -/
def perfectXVel (c x m : ℝ) : ℝ := X x*(m*(1-m)/2-c)

/-- Manipulation-intensity derivative for a perfect private signal. -/
def perfectMVel (η k x m : ℝ) : ℝ := η*M m*activeB (1/2) k x m

/-- One coordinate of the two-population coordination replicator. -/
def coordXVel (γ c x y : ℝ) : ℝ := X x*(γ*y-c)

/-- Product of signed deviations from the saddle's coordinates. -/
def coordProduct (p q : ℝ) (x y : ℝ) : ℝ := (x-p)*(y-q)

/-- Verification-frequency derivative on the active branch. -/
def activeXVel (b H c x m : ℝ) : ℝ := X x*activeF b H c m

/-- Manipulation-intensity derivative on the active branch. -/
def activeMVel (b η k x m : ℝ) : ℝ := η*M m*activeB b k x m

/-- Linked-access gross information gain for all manipulation intensities. -/
def fullGain (a m : ℝ) : ℝ := (1-m)*max 0 (m-a)/2

/-- Net selection payoff including the flat inactive and quadratic active regions. -/
def fullF (a c m : ℝ) : ℝ := fullGain a m-c

/-- Manipulation derivative in rescaled shooting time. -/
def shootingW (b k : ℝ) (x m : ℝ→ℝ) (t : ℝ) : ℝ := shootingF b k (m t)-x t

/-- Union of open radius-d/2 intervals around the peak centers. -/
def disjointPeakIntervals {I : Type*} (b : I→ℝ) (d : ℝ) : Set ℝ :=
  ⋃ i, Ioo (b i-d/2) (b i+d/2)

/-- Critical value at which both strip roots have zero trace. -/
def shootingK0 (b : ℝ) : ℝ := 1/(2*b)

/-- Parameter threshold at which the lower equilibrium meets x=1. -/
def shootingDl (a l : ℝ) : ℝ := 1-a/(2*l)

/-- Boundary saddle manipulation coordinate. -/
def shootingN (a k : ℝ) : ℝ := a/(2*(1-k))

/-- Shooting connection: starts at the wall tangent, travels with positive rescaled normal velocity, and converges to the boundary saddle. -/
def criticalConnectionAt (a b l H c η k : ℝ) : Prop :=
  k∈Ioo (shootingDl a l) (shootingK0 b) ∧ ∃ x m : ℝ→ℝ,
    Continuous x ∧ Continuous m ∧
    (m 0=a ∧ x 0=shootingF b k a) ∧
    (∀ t≥0,0<x t ∧ x t<1) ∧
    (∀ t>0,m t∈Ioo a (shootingN a k)) ∧
    (∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t) ∧
    (∀ t≥0,HasDerivAt m (shootingW b k x m t) t) ∧
    (∀ t>0,0<shootingW b k x m t) ∧
    Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN a k))

/-- The parameter of a critical connection when one exists, otherwise zero; uniqueness is proved on the physical domain. -/
def shootingCriticalParameter (q c η : ℝ) : ℝ := by
  classical
  exact if h : ∃ k,criticalConnectionAt (leftThreshold q) (center q) (rootL q c) (height q) c η k
    then Classical.choose h else 0

/-- Normal velocity inclusion: inactive or active outside the wall, their convex interval at the wall. -/
def fullFilippovNormal (a b k x m B : ℝ) : Prop :=
  (m<a → B=inactiveB k m) ∧ (a<m → B=activeB b k x m) ∧
  (m=a → activeB b k x m ≤ B ∧ B ≤ inactiveB k m)

theorem slidingRealContinuousSMul : ContinuousSMul ℝ ℝ := inferInstance

/-- Periodic solution of the stated one-sided Filippov dynamics with a genuine active excursion and nonzero terminal sliding interval. -/
def slidingPeriodicSolution (a b _H c k η P : ℝ) (x m B : ℝ→ℝ) : Prop :=
  0<P ∧ Continuous x ∧ Continuous m ∧
  (∀ t,x (t+P)=x t ∧ m (t+P)=m t) ∧
  (∀ t,0<x t ∧ x t<1 ∧ a≤m t ∧ m t<b) ∧
  (∀ t,@HasDerivWithinAt ℝ _ ℝ _ _ _ slidingRealContinuousSMul x (X (x t)*fullF a c (m t)) (Ioi t) t) ∧
  (∀ t,@HasDerivWithinAt ℝ _ ℝ _ _ _ slidingRealContinuousSMul m (η*M (m t)*B t) (Ioi t) t) ∧
  (∀ t,fullFilippovNormal a b k (x t) (m t) (B t)) ∧
  (m 0=a ∧ x 0=shootingF b k a) ∧
  (∃ t∈Ioo 0 P,a<m t) ∧ ∃ U∈Ioo 0 P,∀ t∈Icc U P,m t=a

/-- Parameter triple (private-signal accuracy, verification cost, adaptation rate). -/
abbrev CriticalParams := ℝ×(ℝ×ℝ)

/-- Critical shooting parameter as a function of all three physical parameters. -/
def jointCriticalParameter (p : CriticalParams) : ℝ := shootingCriticalParameter p.1 p.2.1 p.2.2

/-- Interior trajectories absolutely continuous on every finite future interval, satisfying the full equations and wall inclusion almost everywhere. -/
def interiorACFilippovAfter (a b c k η s : ℝ) (x m B : ℝ→ℝ) : Prop :=
  (∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1)) ∧
  ∀ T≥s,AbsolutelyContinuousOnInterval x s T ∧ AbsolutelyContinuousOnInterval m s T ∧
    ∀ᵐ t ∂volume,t∈Icc s T →
      HasDerivAt x (X (x t)*fullF a c (m t)) t ∧
      HasDerivAt m (η*M (m t)*B t) t ∧ fullFilippovNormal a b k (x t) (m t) (B t)

/-- Open physical parameter domain for imperfect private signals and positive submaximal costs. -/
def criticalParameterOpenDomain : Set CriticalParams :=
  {p | 1/2<p.1 ∧ p.1<1 ∧ 0<p.2.1 ∧ p.2.1<height p.1 ∧ 0<p.2.2}

/-- Manipulation coordinate of the extinction limit. -/
def extinctionM (k:ℝ) : ℝ := if k≤1/2 then 1 else 1/(2*k)

/-- Nonlinear small-energy period's limiting angular frequency. -/
def criticalFrequency (b r k η:ℝ) : ℝ :=
  |r-b| * Real.sqrt (η*M r*X k)
end PalomarModel

namespace PalomarIV
open PalomarModel
open ViramelisIV (TraceBits bitParity AdaptiveQuery observedTrace seen ParityClass uniformTraceScore parityGuessErr fullVectorScore fullParityGuess)

theorem accuracy_formula : ∀ (p q t0 t1 : ℝ),
    accuracy p q t0 t1 =
      (1+max |p+q-1| |t0-t1|+max |p-q| |t0-t1|)/2 := by
  exact @ViramelisIV.accuracy_formula

#print axioms PalomarIV.accuracy_formula

theorem accuracy_robust_iff : ∀ (p q t0 t1 : ℝ) (hp : 1/2 ≤ p) (hq : 1/2 ≤ q),
    accuracy p q t0 t1 = max p q ↔ |t0-t1| ≤ |p-q| := by
  exact @ViramelisIV.accuracy_robust_iff

#print axioms PalomarIV.accuracy_robust_iff

theorem restricted_disagreement_formula : ∀ (h0 h1 : ℝ),
    restrictedDisagreeAccuracy h0 h1 = 1/2+|h1-h0|/4 := by
  exact @ViramelisIV.restricted_disagreement_formula

#print axioms PalomarIV.restricted_disagreement_formula

theorem unrestricted_disagreement_formula : ∀ (h0 h1 : ℝ),
    accuracy (1/2) (1/2) ((1-h0)/2) ((1-h1)/2) = 1/2+|h1-h0|/2 := by
  exact @ViramelisIV.unrestricted_disagreement_formula

#print axioms PalomarIV.unrestricted_disagreement_formula

theorem escalation_unique_nash : ∀ (n : ℕ) (p eps α β : ℝ)
    (hp : eps < p) (hα : 0 < α) (hae : α < eps)
    (hβ : 0 < β) (ha : (n:ℝ)*α < p-eps) (hb : (n+1)*β < p-eps)
    (u v : Fin (n+2) → ℝ),
    mixedNash (senderMatrix n p eps α) (listenerMatrix n p eps β) u v ↔
    u=dWeights n p eps β ∧ v=rWeights n p eps α := by
  exact @ViramelisIV.escalation_unique_nash

#print axioms PalomarIV.escalation_unique_nash

theorem sharp_restoration_population : ∀ (d : ℝ) (hd : 0≤d ∧ d≤27/80),
    ∃ (w1 w2 : Bool → ℝ) (s : Bool → ℝ),
      (∀ i, 0≤w1 i ∧ 0≤w2 i ∧ 0≤s i) ∧
      (∑ i,w1 i)=1/2 ∧ (∑ i,w2 i)=1/2 ∧
      (∑ i,w1 i*effortDemand (7/16) (s i))+
        (∑ i,w2 i*effortDemand (19/80) (s i))=d ∧
      (∑ i,w1 i*restoredDemand (7/16) (s i))+
        (∑ i,w2 i*restoredDemand (19/80) (s i))=restorationBound d := by
  exact @ViramelisIV.sharp_restoration_population

#print axioms PalomarIV.sharp_restoration_population

theorem measure_grid_global_physical : ∀ {I J:Type*} [MeasurableSpace I] [Fintype J] (μ:Measure I) [IsProbabilityMeasure μ]
    (a c:I→ℝ) (ha:∀ i,0≤a i ∧ a i≤1) (hc:∀ i,0≤c i)
    (ham:Measurable a) (hcm:Measurable c) (grid:J→ℝ) (H M:ℝ)
    (hgrid:∀ j,measureOptionValue μ (fun i=>(1+a i)/2) (fun i=>(1-a i)^2/8-c i) (grid j)≤M)
    (hmid:∃ j,grid j=1/2)
    (hcover:∀ m:ℝ,1/2≤m → m≤1 → ∃ j k,grid j≤m ∧ m≤grid k ∧ grid j<grid k ∧ grid k-grid j≤H),
    ∀ m:ℝ,0≤m → m≤1 → measureOptionValue μ (fun i=>(1+a i)/2) (fun i=>(1-a i)^2/8-c i) m≤M+H^2/8 := by
  exact @ViramelisIV.measure_grid_global_physical

#print axioms PalomarIV.measure_grid_global_physical

theorem observable_law_iff_curves : ∀ {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (U V : I→ℝ) (U' V' : J→ℝ)
    (hU : Measurable U) (hVm : Measurable V) (hU' : Measurable U') (hVm' : Measurable V')
    (hV : ∀ i, 0≤V i ∧ V i≤U i) (hV' : ∀ i, 0≤V' i ∧ V' i≤U' i)
    (lam : ℕ→ℝ) (hl : ∀ n, 0<lam n) (hmono : Antitone lam) (hlim : Tendsto lam atTop (𝓝 0)),
    (∀ n t, 0≤t → t≤1 → projectionCurve μ U V (lam n) t=projectionCurve ν U' V' (lam n) t) ↔
      jointResponsiveLaw μ U V=jointResponsiveLaw ν U' V' := by
  exact @ViramelisIV.observable_law_iff_curves

#print axioms PalomarIV.observable_law_iff_curves

theorem smooth_omitted_direction_supremum : ∀ (star z : ℝ) (hs : 0≤star) (hz : 0<z ∧ z<1)
    (ls : List ℝ) (hls : ∀ lam∈ls, lam≠star),
    IsLUB (smoothGapSet star z ls) 1 := by
  exact @ViramelisIV.smooth_omitted_direction_supremum

#print axioms PalomarIV.smooth_omitted_direction_supremum

theorem perfect_extinct_equilibrium_limit : ∀ (x m : ℝ→ℝ) (s η k c : ℝ)
    (hη : 0<η) (hk : 1/2<k) (hk1 : k≠1)
    (hf : (1/(2*k))*(1-1/(2*k))/2-c≤0)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η k (x t) (m t)) t),
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k))) := by
  exact @ViramelisIV.perfect_extinct_equilibrium_limit

#print axioms PalomarIV.perfect_extinct_equilibrium_limit

theorem perfect_upper_equilibrium_limit : ∀ (x m : ℝ→ℝ) (s η k c u : ℝ)
    (hη : 0<η) (hu : 1/2<u ∧ u<1)
    (hk : 1/(2*u)<k ∧ k<1) (hf : u*(1-u)/2-c=0)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η k (x t) (m t)) t),
    Tendsto x atTop (𝓝 (nullcline (1/2) k u)) ∧ Tendsto m atTop (𝓝 u) := by
  exact @ViramelisIV.perfect_upper_equilibrium_limit

#print axioms PalomarIV.perfect_upper_equilibrium_limit

theorem perfect_lower_equilibrium_limit : ∀ (x m : ℝ→ℝ) (s η k c l : ℝ)
    (hη : 0<η) (hl : 0<l ∧ l<1/2)
    (hk : 1<k ∧ k<1/(2*l)) (hf : l*(1-l)/2-c=0)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η k (x t) (m t)) t),
    Tendsto x atTop (𝓝 (nullcline (1/2) k l)) ∧ Tendsto m atTop (𝓝 l) := by
  exact @ViramelisIV.perfect_lower_equilibrium_limit

#print axioms PalomarIV.perfect_lower_equilibrium_limit

theorem perfect_critical_all_interior_limits : ∀ (x m : ℝ → ℝ) (s η c : ℝ)
    (hη : 0<η) (hc : 0<c ∧ c<1/8)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (perfectXVel c (x t) (m t)) t)
    (hmd : ∀ t≥s, HasDerivAt m (perfectMVel η 1 (x t) (m t)) t),
    ∃ r, rootL 1 c<r ∧ r<rootU 1 c ∧ Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 r) := by
  exact @ViramelisIV.perfect_critical_all_interior_limits

#print axioms PalomarIV.perfect_critical_all_interior_limits

theorem randomized_partial_parity_bound : ∀ {d r : ℕ} {ι : Type*} [Fintype ι]
    (trees : ι → AdaptiveQuery d) (score : ι → List (Fin d × Bool) → ℝ)
    (w : ι → ℝ) (p e : ℝ)
    (hr : r<d) (hb : ∀ j z, (seen (observedTrace z (trees j))).card ≤ r)
    (hp : 0≤p ∧ p≤1/2) (hs : ∀ j s, 0≤score j s ∧ score j s≤1)
    (hw : ∀ j, 0≤w j) (hn : ∑ j,w j=1),
    p ≤ ∑ j,w j * parityGuessErr p e (trees j) (score j) := by
  exact @ViramelisIV.randomized_partial_parity_bound

#print axioms PalomarIV.randomized_partial_parity_bound

theorem coordination_general_classification : ∀ (x y : ℝ→ℝ) (s γ p q : ℝ)
    (hg : 0<γ) (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (hstate : ∀ t≥s,(0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s,HasDerivAt x (coordXVel γ (γ*q) (x t) (y t)) t)
    (hyd : ∀ t≥s,HasDerivAt y (coordXVel γ (γ*p) (y t) (x t)) t),
    ((coordProduct p q (x s) (y s)≤0 ∧ binaryEntropyGap q (y s)=binaryEntropyGap p (x s)) →
        Tendsto x atTop (𝓝 p) ∧ Tendsto y atTop (𝓝 q)) ∧
    (¬(coordProduct p q (x s) (y s)≤0 ∧ binaryEntropyGap q (y s)=binaryEntropyGap p (x s)) →
      (Tendsto x atTop (𝓝 1) ∧ Tendsto y atTop (𝓝 1)) ∨
      (Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0))) := by
  exact @ViramelisIV.coordination_general_classification

#print axioms PalomarIV.coordination_general_classification

theorem shooting_critical_parameter_spec : ∀ (q c η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η),
    criticalConnectionAt (leftThreshold q) (center q) (rootL q c) (height q) c η (shootingCriticalParameter q c η) ∧
    ∀ k,criticalConnectionAt (leftThreshold q) (center q) (rootL q c) (height q) c η k →
      k=shootingCriticalParameter q c η := by
  exact @ViramelisIV.shooting_critical_parameter_spec

#print axioms PalomarIV.shooting_critical_parameter_spec

theorem article_critical_cost_derivative : ∀ (q c η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η),
    let a:=leftThreshold q
    let b:=center q
    let H:=height q
    let k:=shootingCriticalParameter q c η
    ∃ (x m E : ℝ→ℝ) (Ik Ic : ℝ),
      (m 0=a ∧ x 0=shootingF b k a) ∧
      (∀ t≥0,(0<x t ∧ x t<1) ∧ m t∈Icc a (shootingN a k)) ∧
      (∀ t>0,m t∈Ioo a (shootingN a k)) ∧
      (∀ t≥0,HasDerivAt x (X (x t)*shootingG b H c η (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (shootingW b k x m t) t) ∧
      Tendsto x atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 (shootingN a k)) ∧
      E 0=1 ∧ (∀ t,0<E t) ∧
      (∀ t≥0,HasDerivAt E (-E t*shootingSlope b k (m t)) t) ∧ 0<Ik ∧ 0<Ic ∧
      Tendsto (fun t=>∫ u in 0..t,E u*shootingH b (m u)*shootingG b H c η (m u)) atTop (𝓝 Ik) ∧
      Tendsto (fun t=>∫ u in 0..t,E u*(shootingF b k (m u)-x u)/(η*M (m u)*(b-m u))) atTop (𝓝 Ic) ∧
      HasDerivAt (fun z=>shootingCriticalParameter q z η) (Ic/Ik) c := by
  exact @ViramelisIV.article_critical_cost_derivative

#print axioms PalomarIV.article_critical_cost_derivative

theorem article_ac_attracting_cycle : ∀ (q c η k : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingCriticalParameter q c η<k ∧ k<shootingK0 (center q)),
    let a:=leftThreshold q
    let b:=center q
    ∃ (P : ℝ) (Y N C : ℝ→ℝ),slidingPeriodicSolution a b (height q) c k η P Y N C ∧
      ∀ s,∃ r>0,∀ (x m B : ℝ→ℝ),interiorACFilippovAfter a b c k η s x m B →
        |x s-Y s|<r → |m s-N s|<r →
        ∃ T>s, m T=a ∧ x T=(1/2-k*a)/(b-a) ∧
          (∀ t≥T,x (t+P)=x t ∧ m (t+P)=m t) ∧
          (∀ t≥T,x t=Y (t-T) ∧ m t=N (t-T)) := by
  intro q c η k hq hq1 hc hH hη hk
  dsimp only
  let a := ViramelisIV.leftThreshold q
  let b := ViramelisIV.center q
  obtain ⟨ha,ha1,hb,hb1,hab,hk0,hI⟩ :=
    ViramelisIV.article_cycle_parameter_signs q c η k hq hq1 hc hH hη hk
  obtain ⟨P,Y,N,C,hper,hcap⟩ :=
    ViramelisIV.article_ac_attracting_cycle q c η k hq hq1 hc hH hη hk
  refine ⟨P,Y,N,C,hper,?_⟩
  intro s
  obtain ⟨r,hr,hnear⟩ := hcap s
  refine ⟨r,hr,?_⟩
  intro x m B hsol hx hm
  obtain ⟨T,hT,hmT,hxT,hperiod⟩ := hnear x m B hsol hx hm
  have hY0 : Y 0=(1/2-k*a)/(b-a) :=
    hper.2.2.2.2.2.2.2.2.1.2.trans (ViramelisIV.shootingF_at_tangent a b k hb hab)
  have hN0 : N 0=a := hper.2.2.2.2.2.2.2.2.1.1
  have href := ViramelisIV.right_periodic_shift a b (ViramelisIV.height q) c k η P T Y N C ha hb1 hper
  have hmatch := ViramelisIV.ac_matches_right_filippov a b c k η T x m B
    (fun t=>Y (t-T)) (fun t=>N (t-T)) (fun t=>C (t-T)) ha hab ⟨hb,hb1⟩ hη
    (ViramelisIV.ac_filippov_after_mono a b c k η s T x m B hsol hT.le) href
    (by rw [sub_self,hY0]; exact hxT) (by rw [sub_self,hN0]; exact hmT)
  exact ⟨T,hT,hmT,hxT,hperiod,hmatch⟩

#print axioms PalomarIV.article_ac_attracting_cycle

theorem ac_upper_attracting_complete : ∀ (x m B : ℝ→ℝ) (s q η k c : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc0 : 0<c) (hH : c<height q)
    (hη : 0<η) (hk : k<1/(2*center q))
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B)
    (hs : center q<m s),
    (k≤1/2 → Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 1)) ∧
    (1/2<k → k≤1/(2*rootU q c) → Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k)))) ∧
    (1/(2*rootU q c)<k → Tendsto x atTop (𝓝 (nullcline (center q) k (rootU q c))) ∧ Tendsto m atTop (𝓝 (rootU q c))) := by
  exact @ViramelisIV.ac_upper_attracting_complete

#print axioms PalomarIV.ac_upper_attracting_complete

theorem ac_lower_attracting_complete : ∀ (x m B : ℝ→ℝ) (s q η k c : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q)
    (hη : 0<η) (hk : 1/(2*center q)<k)
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B)
    (hs : m s<center q),
    (k<1/(2*rootL q c) → Tendsto x atTop (𝓝 (nullcline (center q) k (rootL q c))) ∧ Tendsto m atTop (𝓝 (rootL q c))) ∧
    (1/(2*rootL q c)≤k → Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (1/(2*k)))) := by
  exact @ViramelisIV.ac_lower_attracting_complete

#print axioms PalomarIV.ac_lower_attracting_complete

theorem article_joint_critical_smooth_on_domain : ContDiffOn ℝ (⊤:ℕ∞) jointCriticalParameter criticalParameterOpenDomain := by
  exact @ViramelisIV.article_joint_critical_smooth_on_domain

#print axioms PalomarIV.article_joint_critical_smooth_on_domain

theorem critical_upper_small_period_exists : ∀ (b r H c k η ε:ℝ)
    (hb:0<b ∧ b<1) (hr:b<r ∧ r<1) (hk:0<k ∧ k<1) (hη:0<η)
    (hd:1/2-k*b=0) (hf:activeF b H c r=0) (he:0<ε),
    ∃ δ>0,∀ V∈Ioo (0:ℝ) δ,∃ (P:ℝ) (x m:ℝ→ℝ),0<P ∧
      (∀ t≥0,(0<x t ∧ x t<1) ∧ b<m t ∧ m t<1) ∧
      (∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t) ∧
      (∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t) ∧
      (∀ t∈Ioo (0:ℝ) P,¬ (x t=x 0 ∧ m t=m 0)) ∧
      (∀ t≥0,activeEnergy b r k η (x t) (m t)=V) ∧
      |P-2*Real.pi/criticalFrequency b r k η|<ε := by
  exact @ViramelisIV.critical_upper_small_period_exists

#print axioms PalomarIV.critical_upper_small_period_exists

theorem critical_lower_small_period_exists : ∀ (a b r H c k η ε:ℝ)
    (hb:0<b ∧ b<1) (ha:0<a ∧ a<r) (hr:r<b) (hk:0<k ∧ k<1) (hη:0<η)
    (hd:1/2-k*b=0) (hf:activeF b H c r=0) (he:0<ε),
    ∃ δ>0,∀ V∈Ioo (0:ℝ) δ,∃ (P:ℝ) (x m:ℝ→ℝ),0<P ∧
      (∀ t≥0,(0<x t ∧ x t<1) ∧ a<m t ∧ m t<b) ∧
      (∀ t≥0,HasDerivAt x (activeXVel b H c (x t) (m t)) t) ∧
      (∀ t≥0,HasDerivAt m (activeMVel b η k (x t) (m t)) t) ∧
      (∀ t≥0,x (t+P)=x t ∧ m (t+P)=m t) ∧
      (∀ t∈Ioo (0:ℝ) P,¬ (x t=x 0 ∧ m t=m 0)) ∧
      (∀ t≥0,activeEnergy b r k η (x t) (m t)=V) ∧
      |P-2*Real.pi/criticalFrequency b r k η|<ε := by
  exact @ViramelisIV.critical_lower_small_period_exists

#print axioms PalomarIV.critical_lower_small_period_exists

theorem joint_optimal_exact : ∀ (p q t0 t1 : ℝ) (hp : 1/2 ≤ p) (hq : 1/2 ≤ q),
    (∃ rule : Fin 4 → Bool,
       decoderAccuracy p q t0 t1 rule = accuracy p q t0 t1) ∧
      (∀ rule, decoderAccuracy p q t0 t1 rule ≤
        (1+max (p+q-1) |t0-t1|+max |p-q| |t0-t1|)/2) := by
  exact @ViramelisIV.joint_optimal_exact

#print axioms PalomarIV.joint_optimal_exact

theorem bundled_zero_frequency : ∀ (γ cx cy ρ : ℝ),
    0 < bundledPayoff γ cx cy ρ 0 ↔ cx+cy < 2*γ*ρ := by
  exact @ViramelisIV.bundled_zero_frequency

#print axioms PalomarIV.bundled_zero_frequency

theorem listener_best : ∀ (p eps β : ℝ) (hβ : 0 < β) (d r : ℕ)
    (hd : 0 < d) (hrd : r ≠ d) (hcost : β*d < p-eps),
    listenerPayoff p eps β d r < listenerPayoff p eps β d d := by
  exact @ViramelisIV.listener_best

#print axioms PalomarIV.listener_best

theorem sender_step : ∀ (p eps α : ℝ) (hα : 0 < α) (he : α < eps)
    (r d : ℕ) (hr : 1 ≤ r) (hd : d ≠ r+1)
    (hcost : α*r < p-eps),
    senderPayoff p eps α d r < senderPayoff p eps α (r+1) r := by
  exact @ViramelisIV.sender_step

#print axioms PalomarIV.sender_step

theorem measure_restoration_envelope : ∀ {I J:Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ:Measure I) (ν:Measure J) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s1:I→ℝ) (s2:J→ℝ) (hs1:∀ i,0≤s1 i) (hs2:∀ j,0≤s2 j)
    (hm1:Measurable s1) (hm2:Measurable s2),
    let d1:=(∫ i,effortDemand (7/16) (s1 i) ∂μ)/2
    let d2:=(∫ j,effortDemand (19/80) (s2 j) ∂ν)/2
    let e1:=(∫ i,restoredDemand (7/16) (s1 i) ∂μ)/2
    let e2:=(∫ j,restoredDemand (19/80) (s2 j) ∂ν)/2
    0≤d1+d2 ∧ d1+d2≤27/80 ∧ restorationBound (d1+d2)≤e1+e2 := by
  exact @ViramelisIV.measure_restoration_envelope

#print axioms PalomarIV.measure_restoration_envelope

theorem measure_uniform_fee_rate : ∀ {I : Type*} [MeasurableSpace I] (μ : Measure I)
    [IsProbabilityMeasure μ]
    (v : I → ℝ) (T : ℝ) (hT : 0<T) (hv : ∀ i, 0≤v i ∧ v i≤T)
    (hint : Integrable v μ),
    (∫ i,uniformFeeRate T (v i) ∂μ)=(∫ i,v i ∂μ)/T := by
  intro I _ μ _ v T hT hv _
  exact ViramelisIV.measure_uniform_fee_rate μ v T hT hv

#print axioms PalomarIV.measure_uniform_fee_rate

theorem measure_linked_fee_invasion : ∀ {I : Type*} [MeasurableSpace I] (μ : Measure I)
    [IsProbabilityMeasure μ]
    (a c : I → ℝ) (m κ : ℝ) (ha : ∀ i, 0≤a i) (hc : ∀ i, 0≤c i) (hm : 0≤m ∧ m≤1)
    (hint : Integrable (fun i => optionValue ((1+a i)/2) ((1-a i)^2/8-c i) m) μ),
    κ < measureOptionValue μ (fun i => (1+a i)/2) (fun i => (1-a i)^2/8-c i) m ↔
      8*κ < ∫ i, uniformFeeRate (1/8) (optionValue ((1+a i)/2) ((1-a i)^2/8-c i) m) ∂μ := by
  intro I _ μ _ a c m κ ha hc hm _
  exact ViramelisIV.measure_linked_fee_invasion μ a c m κ ha hc hm

#print axioms PalomarIV.measure_linked_fee_invasion

theorem option_arbitrary_component_count : ∀ (n : ℕ) (hn : 0<n),
    ∃ (a c w : Fin n→ℝ) (κ : ℝ) (b : Fin n→ℝ) (d : ℝ),
      (∀ i, 0<a i ∧ a i<1 ∧ 0<c i) ∧ probabilityVector w ∧ 0<κ ∧ 0<d ∧
      (∀ i, 1/2<b i-d/2 ∧ b i+d/2<1) ∧
      (∀ i j,i≠j → 2*d≤|b i-b j|) ∧
      let S:={m : ℝ | κ<finiteOptionValue w (fun i=>(1+a i)/2) (fun i=>(1-a i)^2/8-c i) m}
      S=disjointPeakIntervals b d ∧
      (∀ i,connectedComponentIn S (b i)=Ioo (b i-d/2) (b i+d/2)) ∧
      (∀ z∈S,∃! i,connectedComponentIn S z=Ioo (b i-d/2) (b i+d/2)) := by
  exact @ViramelisIV.option_arbitrary_component_count

#print axioms PalomarIV.option_arbitrary_component_count

theorem geometric_cutoff_exact : ∀ (δ θ b : ℝ) (hδ : 0 < δ)
    (hθ : 0 < θ) (ht : θ < 1) (hb : 0 < b) (i : ℕ) (hi : 0 < i),
    b < geometricBenefit δ θ i ↔ i ≤ ⌈Real.log (δ/b) / Real.log (1/θ)⌉₊ := by
  exact @ViramelisIV.geometric_cutoff_exact

#print axioms PalomarIV.geometric_cutoff_exact

theorem local_listener_step : ∀ (p : ℝ) (Δ : ℕ → ℝ) (B : ℕ → ℝ)
    (i : ℕ) (hi : 0 < i),
    variableListener p Δ B i (i-1) < variableListener p Δ B i i ↔ B i-B (i-1) < Δ i := by
  exact @ViramelisIV.local_listener_step

#print axioms PalomarIV.local_listener_step

theorem local_sender_step : ∀ (p : ℝ) (Δ : ℕ → ℝ) (A : ℕ → ℝ)
    (i : ℕ) (hi : 0 < i),
    variableSender p Δ A i i < variableSender p Δ A (i+1) i ↔ A (i+1)-A i < Δ i := by
  exact @ViramelisIV.local_sender_step

#print axioms PalomarIV.local_sender_step

theorem full_vector_exact_error : ∀ (d : ℕ) (hd : 0<d) (p e : ℝ),
    (1-p)*((1-e)*fullVectorScore 0 (@fullParityGuess d)+e*fullVectorScore 1 (@fullParityGuess d))+
      p*((1-e)*(1-fullVectorScore 1 (@fullParityGuess d))+e*(1-fullVectorScore 0 (@fullParityGuess d)))=e := by
  exact @ViramelisIV.full_vector_exact_error

#print axioms PalomarIV.full_vector_exact_error

theorem demand_projection : ∀ (a c m ρ t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) (hρ : 0 < ρ),
    demandIndicator a c m ρ t = projectedDemand (a+2*c) (2*c) (1/ρ-1) (m-2*t/ρ) := by
  exact @ViramelisIV.demand_projection

#print axioms PalomarIV.demand_projection

theorem shooting_critical_parameter_limit_at_height : ∀ (q η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hη : 0<η),
    Tendsto (fun c=>shootingCriticalParameter q c η) (𝓝[<] (height q)) (𝓝 (shootingK0 (center q))) := by
  exact @ViramelisIV.shooting_critical_parameter_limit_at_height

#print axioms PalomarIV.shooting_critical_parameter_limit_at_height

theorem adversarial_route_convergence : ∀ (x y : ℝ→ℝ) (s γ cx cy h : ℝ)
    (hg : 0<γ) (hc : cx<h) (hcy : cy<γ)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<y t ∧ y t<1))
    (hxd : ∀ t≥s, HasDerivAt x (X (x t)*(γ*y t+h-cx)) t)
    (hyd : ∀ t≥s, HasDerivAt y (X (y t)*(γ*x t-cy)) t),
    Tendsto x atTop (𝓝 1) ∧ Tendsto y atTop (𝓝 1) := by
  exact @ViramelisIV.adversarial_route_convergence

#print axioms PalomarIV.adversarial_route_convergence

theorem parity_any_score_error : ∀ {d : ℕ} (p e : ℝ) (t : AdaptiveQuery d)
    (score : List (Fin d × Bool) → ℝ) (hs : ∀ s, 0≤score s ∧ score s≤1)
    (_he : 0≤e) (hep : e<p) (hp : p<1/2),
    e ≤ parityGuessErr p e t score := by
  exact @ViramelisIV.parity_any_score_error

#print axioms PalomarIV.parity_any_score_error

theorem perfect_low_k_extinction : ∀ (x m : ℝ→ℝ) (s k η c : ℝ)
    (hη : 0<η) (hk : k≤1/2) (hc : 0<c)
    (hstate : ∀ t≥s, (0<x t ∧ x t<1) ∧ (0<m t ∧ m t<1))
    (hxd : ∀ t≥s, HasDerivAt x (X (x t)*(m t*(1-m t)/2-c)) t)
    (hmd : ∀ t≥s, HasDerivAt m (η*M (m t)*activeB (1/2) k (x t) (m t)) t),
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 1) := by
  exact @ViramelisIV.perfect_low_k_extinction

#print axioms PalomarIV.perfect_low_k_extinction

theorem ac_below_threshold_wall_escape : ∀ (q c η k s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hk : shootingDl (leftThreshold q) (rootL q c)<k ∧ k<shootingCriticalParameter q c η)
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B)
    (hm : m s=leftThreshold q)
    (hx : (1/2-k*leftThreshold q)/(center q-leftThreshold q)≤x s),
    ∃ t≥s,center q<m t := by
  exact @ViramelisIV.ac_below_threshold_wall_escape

#print axioms PalomarIV.ac_below_threshold_wall_escape

theorem article_ac_high_verification_cost : ∀ (q c η k s:ℝ) (x m B:ℝ→ℝ)
    (hq:1/2≤q) (hq1:q≤1) (hη:0<η) (hk:0≤k) (hc:height q<c)
    (hsol:interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B),
    Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (extinctionM k)) := by
  exact @ViramelisIV.article_ac_high_verification_cost

#print axioms PalomarIV.article_ac_high_verification_cost

theorem article_ac_equal_height_regime : ∀ (q k η s:ℝ) (x m B:ℝ→ℝ)
    (hq:1/2<q) (hq1:q≤1) (hk:0≤k) (hη:0<η)
    (hsol:interiorACFilippovAfter (leftThreshold q) (center q) (height q) k η s x m B),
    (k≠shootingK0 (center q) ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 (extinctionM k))) ∨
    (k=shootingK0 (center q) ∧ ∃ r∈Ioo (0:ℝ) 1,Tendsto x atTop (𝓝 r) ∧ Tendsto m atTop (𝓝 (center q))) := by
  exact @ViramelisIV.article_ac_equal_height_regime

#print axioms PalomarIV.article_ac_equal_height_regime

theorem article_critical_cost_positive : ∀ (q c η : ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η),
    ∃ d>0,HasDerivAt (fun z=>shootingCriticalParameter q z η) d c := by
  exact @ViramelisIV.article_critical_cost_positive

#print axioms PalomarIV.article_critical_cost_positive

theorem article_ac_lower_low_k_strict_crossing : ∀ (q c η k s : ℝ) (x m B : ℝ→ℝ)
    (hq : 1/2<q) (hq1 : q<1) (hc : 0<c) (hH : c<height q) (hη : 0<η)
    (hkNonneg : 0≤k) (hk : k≤shootingDl (leftThreshold q) (rootL q c))
    (hsol : interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B),
    ∃ t≥s,center q<m t := by
  exact @ViramelisIV.article_ac_lower_low_k_strict_crossing

#print axioms PalomarIV.article_ac_lower_low_k_strict_crossing

theorem article_ac_upper_high_k_strict_crossing : ∀ (q c η k s:ℝ) (x m B:ℝ→ℝ)
    (hq:1/2<q) (hq1:q<1) (hc:0<c) (hH:c<height q) (hη:0<η)
    (hk:shootingDl (leftThreshold q) (rootU q c)≤k)
    (hk0:shootingK0 (center q)<k)
    (hsol:interiorACFilippovAfter (leftThreshold q) (center q) c k η s x m B),
    ∃ t≥s,m t<center q := by
  exact @ViramelisIV.article_ac_upper_high_k_strict_crossing

#print axioms PalomarIV.article_ac_upper_high_k_strict_crossing

theorem sharp_grid_gap : ∀ (d e:ℝ) (hd:1/2≤d) (he:e≤1) (hde:d<e),
    ∃ a c:ℝ,0≤a ∧ a≤1 ∧ 0≤c ∧
      optionValue ((1+a)/2) ((1-a)^2/8-c) ((d+e)/2)=(e-d)^2/8 ∧
      ∀ m:ℝ,m≤d ∨ e≤m → optionValue ((1+a)/2) ((1-a)^2/8-c) m=0 := by
  exact @ViramelisIV.sharp_grid_gap

#print axioms PalomarIV.sharp_grid_gap

theorem sliding_periodic_orbit_unique : ∀ (a b H c k η P Q:ℝ) (x m B y n C:ℝ→ℝ)
    (ha:0<a) (hab:a<b) (hb:b<1) (hη:0<η)
    (hx:slidingPeriodicSolution a b H c k η P x m B)
    (hy:slidingPeriodicSolution a b H c k η Q y n C),
    range (fun t=>(x t,m t))=range (fun t=>(y t,n t)) := by
  exact @ViramelisIV.sliding_periodic_orbit_unique

#print axioms PalomarIV.sliding_periodic_orbit_unique
end PalomarIV
