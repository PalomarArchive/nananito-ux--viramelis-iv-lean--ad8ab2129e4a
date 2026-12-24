# VIRAMELIS IV — The Manipulation Paradox

Viktor Diakin, *The Manipulation Paradox: Evolutionary Origins, Escalation and Collapse of Autonomous Cognition*, [Hexagon 2612.00588v2](https://hexagonmath.org/2612.00588v2) (manuscript version 4.0, 12 December 2026).

This is a substantive Lean formalization of the mathematical models in Sections 2–9 of the paper. It develops decision models, replicator dynamics and Filippov sliding, optimal adaptive parity queries, finite strategic games, measure identification, and optional verification under randomized fees. It is not a test of the proposed social or historical explanation: no new human-participant data were collected, the proposed experiment is not reported as completed, and neither empirical validity nor scientific novelty follows from the kernel checks.

## Independent comparison surface

All 48 statement wrappers (37 principal comparison targets and eleven supporting statements) are stated in `Challenge.lean`, which imports only Lean/Mathlib and gives the relevant mathematical definitions independently. The matching declarations in `Solution.lean` invoke the audited proofs, with identical hypotheses and conclusions. For deterministic structural comparison, the non-recursive model definitions are repeated independently in both files under `PalomarModel` in the same declaration order. The original finite query model is retained under `ViramelisIV` and independently defined in Challenge. The Solution wrappers invoke the original audited proofs; the local sliding-cycle claim also invokes trajectory uniqueness to prove exact phase agreement after tangency, and the two population-fee claims explicitly require a probability measure and integrable surplus. The original general identities remain proved in the underlying modules. The deliberate statement holes occur only in Challenge; no proof imports it. The eleven supporting wrappers are intentionally excluded from `comparator.json`; they remain proved in Solution. All substantive proof modules are unchanged, and the supporting theorems are audited by `AuditAll.lean`.

| Paper section | Compared declaration | Exact mathematical scope |
|---|---|---|
| 3.1 | `PalomarIV.perfect_extinct_equilibrium_limit` | At k>1/2, k≠1, nonpositive root payoff at the extinction manipulation coordinate implies convergence to extinction. |
| 3.1 | `PalomarIV.perfect_upper_equilibrium_limit` | Convergence to the upper interior equilibrium for the exact upper-root and parameter conditions. |
| 3.1 | `PalomarIV.perfect_lower_equilibrium_limit` | Convergence to the lower interior equilibrium for the exact lower-root and parameter conditions. |
| 3.1 | `PalomarIV.perfect_critical_all_interior_limits` | At k=1, every interior smooth trajectory converges to x=1 with manipulation strictly between the two selection roots. |
| 3.1 | `PalomarIV.perfect_low_k_extinction` | Every interior smooth trajectory at k≤1/2 and positive cost tends to (0,1). |
| 3.2 | `PalomarIV.ac_upper_attracting_complete` | All future absolutely continuous Filippov solutions starting above the center have the corresponding extinction or upper-equilibrium limit. |
| 3.2 | `PalomarIV.ac_lower_attracting_complete` | All future absolutely continuous Filippov solutions starting below the center have the corresponding lower-equilibrium or extinction limit. |
| 3.2 | `PalomarIV.critical_upper_small_period_exists` | For every sufficiently small positive upper-strip energy, a genuine periodic orbit exists, with minimal first return and the stated period limit. |
| 3.2 | `PalomarIV.critical_lower_small_period_exists` | The corresponding lower-strip orbit stays strictly above the wall and has the stated minimal-period limit. |
| 3.3 | `PalomarIV.shooting_critical_parameter_spec` | Existence and uniqueness of the critical wall-to-boundary-saddle shooting parameter in its exact open interval. |
| 3.3 | `PalomarIV.article_critical_cost_derivative` | Construction of the actual shooting connection and integrating factor; both improper integrals are positive and the cost derivative is their ratio. |
| 3.3 | `PalomarIV.article_ac_attracting_cycle` | Above the critical threshold and below k0, a nontrivial sliding cycle exists; nearby future AC solutions hit its wall tangency in finite time and thereafter agree with that cycle up to the exhibited phase shift. |
| 3.3 | `PalomarIV.sliding_periodic_orbit_unique` | Any two sliding periodic solutions with the specified tangent initial state have exactly the same geometric orbit, regardless of the period chosen. |
| 3.3 | `PalomarIV.article_joint_critical_smooth_on_domain` | Infinite differentiability of the actual critical parameter jointly in accuracy, cost, and adaptation rate on their open domain. |
| 3.3 | `PalomarIV.shooting_critical_parameter_limit_at_height` | As the cost approaches maximum gain from below, the critical shooting parameter tends to the zero-trace threshold. |
| 3.3 | `PalomarIV.ac_below_threshold_wall_escape` | Below the critical threshold, AC solutions starting on the stated wall segment cross above the center. |
| 3.3 | `PalomarIV.article_ac_high_verification_cost` | Above maximum gain, every stated interior AC solution tends to the extinction equilibrium. |
| 3.3 | `PalomarIV.article_ac_equal_height_regime` | At the cost equal to maximum gain, at the critical fixed value of k, verification frequency converges to a value strictly between zero and one and manipulation intensity converges to the center; other k values lead to extinction. |
| 3.3 | `PalomarIV.article_critical_cost_positive` | The actual derivative with respect to the cost parameter exists and is strictly positive. |
| 3.3 | `PalomarIV.article_ac_lower_low_k_strict_crossing` | At and below the lower parameter threshold (nonnegative k), every such AC solution strictly enters the upper region. |
| 3.3 | `PalomarIV.article_ac_upper_high_k_strict_crossing` | Above the center threshold and at or above the specified upper cutoff, every such AC solution strictly enters the lower region. |
| 6.2 | `PalomarIV.escalation_unique_nash` | The finite two-payoff escalation game has exactly the displayed mixed Nash equilibrium. |
| 6.2 | `PalomarIV.listener_best` | At positive sender depth, the unique listener best response is matching capacity under the strict cost inequality. |
| 6.2 | `PalomarIV.sender_step` | At positive listener capacity, the unique unrestricted sender best response is the next depth under the strict cost inequality. |
| 6.3 | `PalomarIV.geometric_cutoff_exact` | The strict geometric listener-benefit condition is equivalent to the integer ceiling cutoff. |
| 6.3 | `PalomarIV.local_listener_step` | Exact profitability iff the detectable benefit exceeds the listener's next cumulative-cost increment. |
| 6.3 | `PalomarIV.local_sender_step` | Exact profitability iff the detectable benefit exceeds the sender's next cumulative-cost increment. |
| 7 | `PalomarIV.demand_projection` | Exact algebraic reduction of the optional-purchase indicator to a linear type projection. |
| 8.1 | `PalomarIV.observable_law_iff_curves` | For positive decreasing slopes tending to zero, equality of all threshold curves on [0,1] iff the joint responsive-type laws coincide. |
| 8.1 | `PalomarIV.smooth_omitted_direction_supremum` | For a nonnegative target slope and a target threshold strictly between zero and one, any finite measured list omitting the target direction admits target-rate discrepancies with supremum one, even for smooth compactly supported densities. |
| 9.1 | `PalomarIV.measure_grid_global_physical` | For every measurable physical probability mixture, a grid including 1/2 and covering [1/2,1] bounds global value by grid maximum plus spacing squared divided by eight. Integrability is derived from the physical bounds. |
| 9.1 | `PalomarIV.measure_uniform_fee_rate` | For a probability encounter measure and integrable nonnegative surplus bounded above by the fee ceiling, the population purchase fraction equals the integrated surplus divided by the fee ceiling. |
| 9.1 | `PalomarIV.measure_linked_fee_invasion` | On the linked path, with a probability encounter measure and integrable option surplus, the optional trait's payoff exceeds maintenance cost iff the population uniform-fee purchase fraction exceeds eight times that cost. |
| 9.1 | `PalomarIV.option_arbitrary_component_count` | For each positive integer, a finite positive-cost mixture has exactly that many connected superlevel components. |
| 9.1 | `PalomarIV.sharp_grid_gap` | A single admissible type attains that missed peak at the chosen gap midpoint and vanishes outside the gap. |
| 9.2 | `PalomarIV.sharp_restoration_population` | Every restricted rate in [0,27/80] has a feasible two-cost construction attaining the lower envelope exactly. |
| 9.2 | `PalomarIV.measure_restoration_envelope` | For arbitrary measurable nonnegative effort distributions conditional on two equiprobable cue qualities, restricted demand is at most 27/80 and restored demand satisfies the sharp envelope. |

### Supporting statements (not selected for registry comparison)

The binary-decoding formulas, two-trait coordination calculations, and adaptive parity results clarify the paper’s models. They are retained as supporting lemmas, rather than presented as separate principal contributions. Their statements and proofs are unchanged.

| Paper section | Supporting declaration | Exact mathematical scope |
|---|---|---|
| 2.1 | `PalomarIV.accuracy_formula` | Exact Bayes accuracy formula for two symmetric marginal signals with state-dependent dependence. |
| 2.1 | `PalomarIV.accuracy_robust_iff` | Equality with the more accurate individual cue iff the dependence imbalance is no larger than their accuracy difference. |
| 2.1 | `PalomarIV.joint_optimal_exact` | Existence of a rule attaining that accuracy, and the explicit upper bound for every binary rule. |
| 4.1 | `PalomarIV.restricted_disagreement_formula` | Exact restricted disagreement-rule accuracy. |
| 4.1 | `PalomarIV.unrestricted_disagreement_formula` | Exact unrestricted accuracy from two marginally uninformative cues, whose state-dependent disagreement may carry information. |
| 5.1 | `PalomarIV.coordination_general_classification` | Interior trajectories on the opposite-side zero-entropy level converge to the saddle; others fix one of the two corners. |
| 5.2 | `PalomarIV.bundled_zero_frequency` | Strict rare-bundle fitness advantage iff its assortment-adjusted benefit exceeds total costs. |
| 5.3 | `PalomarIV.adversarial_route_convergence` | A sufficiently strong sustained independent advantage for request checking leads both complementary traits to fixation. |
| 6.1 | `PalomarIV.randomized_partial_parity_bound` | A finite randomized mixture of adaptive observation trees with fewer than d distinct queries cannot beat error p. |
| 6.1 | `PalomarIV.full_vector_exact_error` | The full parity decoder attains error epsilon. |
| 6.1 | `PalomarIV.parity_any_score_error` | Under the stated binary-channel error assumptions, any randomized score of an adaptive trace has error at least epsilon. |

### Fidelity and limitations

* Decision model: the observation rows and binary decision rules are explicit. Probabilistic meaning requires the feasibility conditions of the paper; several algebraic inequalities are proved even without these additional conditions.
* Dynamics: the equations are exactly the stated model fields, including the inactive/active branches and convex normal inclusion at the switching wall. The smooth perfect-signal results quantify over interior solutions satisfying the displayed equations; the imperfect-signal results quantify over the defined absolutely continuous solutions on every finite future interval. The local period is proved as a limit of actual first returns, not merely by linearizing the vector field. The global shooting parameter is selected from the explicitly defined genuine connection predicate, and the existence and uniqueness proof establishes that this choice is well-defined on the physical parameter domain. The compared local capture theorem asserts a finite-time hit of the wall tangency, eventual periodicity, and equality of the subsequent trajectory with the displayed cycle translated in time. It is not a claim that arbitrary social trajectories are cyclic.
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
