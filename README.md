# VIRAMELIS IV — The Manipulation Paradox

Viktor Diakin, *The Manipulation Paradox: Evolutionary Origins, Escalation and Collapse of Autonomous Cognition*, [Hexagon 2612.00588v2](https://hexagonmath.org/2612.00588v2) (manuscript version 4.0, 12 December 2026).

This is a substantive Lean formalization of the mathematical models in Sections 2–9 of the paper. It develops decision models, replicator dynamics and Filippov sliding, optimal adaptive parity queries, finite strategic games, measure identification, and optional verification under randomized fees. It is not a test of the proposed social or historical explanation: no new human-participant data were collected, the proposed experiment is not reported as completed, and neither empirical validity nor scientific novelty follows from the kernel checks.

## Independent comparison surface

All 48 statement wrappers (37 principal comparison targets and eleven supporting statements) are stated in `Challenge.lean`, which imports only Lean/Mathlib and gives the relevant mathematical definitions independently. The matching declarations in `Solution.lean` invoke the audited proofs, with identical hypotheses and conclusions. For deterministic structural comparison, the non-recursive model definitions are repeated independently in both files under `PalomarModel` in the same declaration order. The original finite query model is retained under `ViramelisIV` and independently defined in Challenge. The Solution wrappers invoke the original audited proofs; the local sliding-cycle claim also invokes trajectory uniqueness to prove exact phase agreement after tangency, and the two population-fee claims explicitly require a probability measure and integrable surplus. The original general identities remain proved in the underlying modules. The table below gives scoped summaries: the precise quantified hypotheses, definitions, and conclusions are in the named declarations in Challenge.lean. None of the summaries removes any of those hypotheses. The deliberate statement holes occur only in Challenge; no proof imports it. The eleven supporting wrappers are intentionally excluded from `comparator.json`; they remain proved in Solution. All substantive proof modules are unchanged, and the supporting theorems are audited by `AuditAll.lean`.

| Paper section | Compared declaration | Exact mathematical scope |
|---|---|---|
| 3.1 | `PalomarIV.perfect_extinct_equilibrium_limit` | For future interior smooth solutions with η>0, k>1/2, k≠1, and nonpositive selection payoff at m=1/(2k), the limit is (0,1/(2k)). |
| 3.1 | `PalomarIV.perfect_upper_equilibrium_limit` | For η>0 and an upper selection root u∈(1/2,1) satisfying u(1−u)/2=c, if 1/(2u)<k<1, every stated future interior smooth solution tends to (nullcline(1/2,k,u),u). |
| 3.1 | `PalomarIV.perfect_lower_equilibrium_limit` | For η>0 and a lower selection root l∈(0,1/2) satisfying l(1−l)/2=c, if 1<k<1/(2l), every stated future interior smooth solution tends to (nullcline(1/2,k,l),l). |
| 3.1 | `PalomarIV.perfect_critical_all_interior_limits` | For k=1, η>0 and 0<c<1/8, every stated future interior smooth solution converges to x=1 with manipulation strictly between the two selection roots. |
| 3.1 | `PalomarIV.perfect_low_k_extinction` | For k≤1/2, η>0 and c>0, every stated future interior smooth solution tends to (0,1). |
| 3.2 | `PalomarIV.ac_upper_attracting_complete` | For 1/2<q<1, 0<c<height(q), η>0 and k<1/(2·center(q)), every stated future interior AC Filippov solution starting strictly above center(q) has limit (0,1) if k≤1/2, (0,1/(2k)) if 1/2<k≤1/(2·rootU(q,c)), and (nullcline(center(q),k,rootU(q,c)),rootU(q,c)) if 1/(2·rootU(q,c))<k. |
| 3.2 | `PalomarIV.ac_lower_attracting_complete` | For 1/2<q<1, 0<c<height(q), η>0 and k>1/(2·center(q)), every stated future interior AC Filippov solution starting strictly below center(q) has limit (nullcline(center(q),k,rootL(q,c)),rootL(q,c)) if k<1/(2·rootL(q,c)), and (0,1/(2k)) otherwise. |
| 3.2 | `PalomarIV.critical_upper_small_period_exists` | For 0<b<r<1, 0<k<1, η>0, 1/2−kb=0 and activeF(b,H,c,r)=0: for every positive tolerance, every sufficiently small positive upper-strip energy admits a smooth periodic orbit with that energy, minimal first return P and P within the tolerance of 2π/criticalFrequency(b,r,k,η). |
| 3.2 | `PalomarIV.critical_lower_small_period_exists` | For 0<a<r<b<1, 0<k<1, η>0, 1/2−kb=0 and activeF(b,H,c,r)=0: the analogous small-energy smooth periodic orbit stays in a<m<b, with minimal first return P and P within each prescribed positive tolerance of 2π/criticalFrequency(b,r,k,η) for sufficiently small energy. |
| 3.3 | `PalomarIV.shooting_critical_parameter_spec` | For 1/2<q<1, 0<c<height(q) and η>0, the explicitly defined wall-to-boundary-saddle connection exists at exactly one parameter k in its declared open interval (shootingDl,shootingK0). |
| 3.3 | `PalomarIV.article_critical_cost_derivative` | On 1/2<q<1, 0<c<height(q), η>0: construction of the actual shooting connection and integrating factor; both specified improper integrals Ik and Ic converge to positive values and the cost derivative is Ic/Ik. |
| 3.3 | `PalomarIV.article_ac_attracting_cycle` | For 1/2<q<1, 0<c<height(q), η>0 and criticalParameter<k<shootingK0(center(q)), a nontrivial sliding cycle exists; sufficiently close future interior AC Filippov solutions at each initial phase hit its wall tangency in finite time and thereafter agree with that cycle up to the exhibited phase shift. |
| 3.3 | `PalomarIV.sliding_periodic_orbit_unique` | For 0<a<b<1 and η>0, any two solutions of the specified one-sided sliding-periodic predicate (including the tangent initial state) have exactly the same geometric orbit, regardless of the period chosen. |
| 3.3 | `PalomarIV.article_joint_critical_smooth_on_domain` | Infinite differentiability of the actual critical parameter jointly on the open domain 1/2<q<1, 0<c<height(q), η>0. |
| 3.3 | `PalomarIV.shooting_critical_parameter_limit_at_height` | For 1/2<q<1 and η>0, as c tends to height(q) from below the critical shooting parameter tends to shootingK0(center(q)). |
| 3.3 | `PalomarIV.ac_below_threshold_wall_escape` | For 1/2<q<1, 0<c<height(q), η>0 and shootingDl(leftThreshold(q),rootL(q,c))<k<criticalParameter(q,c,η), interior future AC Filippov solutions starting on the stated wall segment at or beyond the tangent verification coordinate reach m>center(q). |
| 3.3 | `PalomarIV.article_ac_high_verification_cost` | For 1/2≤q≤1, η>0, k≥0 and c>height(q), every stated interior future AC Filippov solution tends to (0,extinctionM(k)). |
| 3.3 | `PalomarIV.article_ac_equal_height_regime` | For 1/2<q≤1, η>0 and k≥0, with c=height(q): at k=shootingK0(center(q)), verification frequency converges to a value strictly between zero and one and manipulation intensity to center(q); otherwise the limit is (0,extinctionM(k)). |
| 3.3 | `PalomarIV.article_critical_cost_positive` | For 1/2<q<1, 0<c<height(q), η>0, the actual derivative of the critical parameter with respect to cost exists and is strictly positive. |
| 3.3 | `PalomarIV.article_ac_lower_low_k_strict_crossing` | For 1/2<q<1, 0<c<height(q), η>0 and 0≤k≤shootingDl(leftThreshold(q),rootL(q,c)), every stated future interior AC Filippov solution reaches m>center(q). |
| 3.3 | `PalomarIV.article_ac_upper_high_k_strict_crossing` | For 1/2<q<1, 0<c<height(q), η>0, k≥shootingDl(leftThreshold(q),rootU(q,c)) and k>shootingK0(center(q)), every stated future interior AC Filippov solution reaches m<center(q). |
| 6.2 | `PalomarIV.escalation_unique_nash` | In the finite (n+2)-action two-payoff escalation game, when ε<p, 0<α<ε, β>0, nα<p−ε and (n+1)β<p−ε, the sole mixed Nash pair is the displayed dWeights and rWeights. |
| 6.2 | `PalomarIV.listener_best` | For positive integer sender depth d and β>0 with βd<p−ε, matching listener capacity d strictly dominates every other capacity. |
| 6.2 | `PalomarIV.sender_step` | For listener capacity r≥1, 0<α<ε and αr<p−ε, sender depth r+1 strictly dominates every other nonnegative integer depth. |
| 6.3 | `PalomarIV.geometric_cutoff_exact` | For δ>0, 0<θ<1, b>0 and positive integer i, b<geometricBenefit(δ,θ,i) iff i≤ceil(log(δ/b)/log(1/θ)), with the ceiling in the natural numbers. |
| 6.3 | `PalomarIV.local_listener_step` | For integer i>0, moving from capacity i−1 to i against sender depth i is strictly profitable iff the benefit Δ(i) exceeds B(i)−B(i−1). |
| 6.3 | `PalomarIV.local_sender_step` | For integer i>0, moving from depth i to i+1 against listener capacity i is strictly profitable iff the benefit Δ(i) exceeds A(i+1)−A(i). |
| 7 | `PalomarIV.demand_projection` | For c≥0, t≥0 and ρ>0, exact algebraic equality of demandIndicator(a,c,m,ρ,t) and projectedDemand(a+2c,2c,1/ρ−1,m−2t/ρ). |
| 8.1 | `PalomarIV.observable_law_iff_curves` | For finite measures with measurable coordinates U,V and U′,V′ satisfying 0≤V≤U and 0≤V′≤U′, and positive nonincreasing slopes tending to zero, equality of all threshold curves at those slopes on [0,1] iff the joint responsive-type laws coincide. |
| 8.1 | `PalomarIV.smooth_omitted_direction_supremum` | For nonnegative target slope and target threshold strictly between zero and one, any finite list of measured slopes omitting the target has absolute target-rate discrepancy supremum one among pairs of smooth compactly supported unit-mass densities agreeing at every threshold in all measured directions. |
| 9.1 | `PalomarIV.measure_grid_global_physical` | For a probability encounter measure with measurable a∈[0,1] and c≥0, a finite grid containing 1/2 with brackets of positive width at most H for each m∈[1/2,1], and grid values bounded by M, every value on [0,1] is at most M+H²/8. Integrability is derived from physical bounds. |
| 9.1 | `PalomarIV.measure_uniform_fee_rate` | For T>0, a probability encounter measure and integrable surplus v with 0≤v≤T everywhere, the population uniform-fee purchase fraction equals the integrated surplus divided by T. |
| 9.1 | `PalomarIV.measure_linked_fee_invasion` | For the linked path with a≥0, c≥0, m∈[0,1], a probability encounter measure and integrable option surplus, the option value exceeds maintenance cost κ iff the population uniform-fee purchase fraction (fee ceiling 1/8) exceeds 8κ. |
| 9.1 | `PalomarIV.option_arbitrary_component_count` | For each positive integer n, there exists a finite n-type probability mixture with 0<a<1 and c>0 per type, and positive κ and gap-width parameter, whose strict superlevel set has exactly n connected open-interval components. |
| 9.1 | `PalomarIV.sharp_grid_gap` | For every gap [d,e] with 1/2≤d<e≤1, one type with a∈[0,1], c≥0 attains option value (e−d)²/8 at its midpoint and has value zero at m≤d or m≥e. |
| 9.2 | `PalomarIV.sharp_restoration_population` | For every restricted rate d∈[0,27/80], there exist nonnegative two-point effort costs and two nonnegative weight rows of mass 1/2 for the fixed cue qualities 7/16 and 19/80, attaining the restored lower envelope exactly. |
| 9.2 | `PalomarIV.measure_restoration_envelope` | For two probability measures and arbitrary nonnegative measurable effort costs with the two fixed equiprobable cue qualities 7/16 and 19/80, the restricted rate lies in [0,27/80] and the restored rate is at least restorationBound(restricted rate). |

### Supporting statements (not selected for registry comparison)

The binary-decoding formulas, two-trait coordination calculations, and adaptive parity results clarify the paper’s models. They are retained as supporting lemmas, rather than presented as separate principal contributions. Their statements and proofs are unchanged.

| Paper section | Supporting declaration | Exact mathematical scope |
|---|---|---|
| 2.1 | `PalomarIV.accuracy_formula` | Exact algebraic Bayes accuracy formula for the two specified symmetric marginal-signal rows; probability interpretation uses feasibility of the rows. |
| 2.1 | `PalomarIV.accuracy_robust_iff` | When p,q≥1/2, the defined accuracy equals max(p,q) iff the dependence imbalance is no larger than their accuracy difference. |
| 2.1 | `PalomarIV.joint_optimal_exact` | When p,q≥1/2, existence of a binary rule attaining the defined accuracy and the explicit upper bound for every binary rule. |
| 4.1 | `PalomarIV.restricted_disagreement_formula` | Exact restricted disagreement-rule accuracy. |
| 4.1 | `PalomarIV.unrestricted_disagreement_formula` | Exact unrestricted accuracy from two marginally uninformative cues, whose state-dependent disagreement may carry information. |
| 5.1 | `PalomarIV.coordination_general_classification` | For γ>0, saddle coordinates p,q∈(0,1) and the stated future interior smooth solutions, those on the specified opposite-side zero-entropy level converge to the saddle; the others tend to one of the two corners. |
| 5.2 | `PalomarIV.bundled_zero_frequency` | Strict rare-bundle fitness advantage iff its assortment-adjusted benefit exceeds total costs. |
| 5.3 | `PalomarIV.adversarial_route_convergence` | For γ>0, independent advantage h>cx and cy<γ, the specified future interior smooth solutions of the two-coordinate model tend to (1,1). |
| 6.1 | `PalomarIV.randomized_partial_parity_bound` | For 0≤p≤1/2, probability weights on finitely many trees and scores in [0,1], if every realized tree trace uses at most r<d distinct coordinates then average parity-guess error is at least p. |
| 6.1 | `PalomarIV.full_vector_exact_error` | For dimension d>0, the displayed full parity decoder has the defined error ε. |
| 6.1 | `PalomarIV.parity_any_score_error` | For 0≤ε<p<1/2 and adaptive trace scores in [0,1], the defined parity-guess error is at least ε. |

### Fidelity and limitations

* Decision model: the observation rows and binary decision rules are explicit. Probabilistic meaning requires the feasibility conditions of the paper; several algebraic inequalities are proved even without these additional conditions.
* Dynamics: the equations are exactly the stated model fields, including the inactive/active branches and convex normal inclusion at the switching wall. The smooth perfect-signal results quantify over interior solutions satisfying the displayed equations and the parameter restrictions in the table; in particular the critical perfect-signal result requires 0<c<1/8. The attracting-strip results require opposing strict inequalities on k relative to 1/(2·center(q)); the imperfect-signal results quantify over the defined absolutely continuous solutions on every finite future interval. The local period is proved as a limit of actual first returns, not merely by linearizing the vector field. The global shooting parameter is selected from the explicitly defined genuine connection predicate, and the existence and uniqueness proof establishes that this choice is well-defined on the physical parameter domain. The compared local capture theorem asserts a finite-time hit of the wall tangency, eventual periodicity, and equality of the subsequent trajectory with the displayed cycle translated in time. It is not a claim that arbitrary social trajectories are cyclic.
* Finite games and queries: the randomized partial-query bound is for finite mixtures of deterministic adaptive query trees with a hard distinct-coordinate budget. It uses exact parity-class averages rather than an empirical learner. The finite Nash theorem uses the simultaneous two-payoff game, while the diminishing-return cutoff concerns the prescribed local invasions, not global evolutionary convergence.
* Measure identification and omitted directions: the law equivalence uses the displayed measurable type coordinates, finite measures, positive nonincreasing slopes approaching zero, and exact population curves. The omitted-direction proof is a constructive smooth-density argument in the feasible open triangle, with a nonnegative target slope and target threshold strictly between zero and one. It is not a statistical guarantee from noisy or finite samples.
* Optional verification: the physical grid theorem assumes measurable encounter parameters in their physical range and derives integrability of the bounded optional surplus, and the sharpness construction is single-type. The two population fee results explicitly require an integrable surplus with respect to a probability encounter measure, preventing nonintegrable total-integral conventions from being interpreted as population fractions. The restored-access bound is proved for arbitrary measurable nonnegative conditional effort distributions with the paper's equally weighted cue qualities and uniform fee protocol. The 30% to 82.5% example is a conditional mathematical prediction, not a measured effect.

The publication's contextual narrative, historical interpretation, literature claims, reported third-party studies and proposed research protocol are outside the formal comparison. Only the 37 principal declarations are submitted for registry comparison. The eleven supporting wrappers and all other supporting mathematical results remain in the audited code; no separate registry verification is asserted for them in this submission.

## Reproduce

Use the repository source at the recorded commit. The separately included `Viramelis_IV_Publication_Verified_48.zip` preserves the earlier locally verified snapshot, before the manifest and structural-comparison packaging refinements.

Lean `4.36.0`, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake exe cache get
lake build
lake build Challenge
lake env lean -DwarningAsError=true AuditAll.lean
```

The development has 485 substantive Lean modules and 1,286 distinct audited declarations (1,287 individual axiom checks in the original staged logs, one repeated). The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The independent Challenge intentionally contains 48 unproved statement declarations; Solution and the supporting proof modules do not. The Palomar Comparator configuration specifies 37 exact principal comparison declarations; eleven further checked wrappers remain supporting statements outside that selected scope.

This formalization was produced with AI assistance (OpenAI ChatGPT Dots, Nova Neyronovna) under Viktor Diakin's direction. The formalized results are attributed to the human author; AI assistance is disclosed. Machine verification, including any subsequent Palomar automated editorial review, is not independent human peer review or a novelty certificate.

License: CC BY 4.0.
