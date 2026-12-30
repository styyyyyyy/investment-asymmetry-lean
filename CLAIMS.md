# Claim register

Every numbered result of the main text and the Online Appendix is listed with its Lean statement. Start from [Main](IA/Main.lean) and [Paper](IA/Paper.lean), which use the notation of the paper. The other modules write a = γRc, b = γRF, m = θ̂₀ − R and E = exp(−γRκ). The [index](checks/theorems.csv) gives the file and line of each theorem.

The [run log](Lean-check.txt) records the build, the axiom audit and the replay.

## What is assumed

[Filtering](IA/Filtering.lean) defines the model. The payoff θ is normal. The signal is Z_q = θq + B_q. The noise B is a continuous centered Gaussian process with covariance min(u, t), independent of θ. The filter, the independent increments of the posterior mean and the law of the posterior error are proved from this.

A stopping rule is a nonnegative stopping time of the observation filtration (`IsRule`). `Admissible` is the uniform integrability class of Section 4.

## Main manuscript

| Result | Lean statement |
|---|---|
| Lemma 1 | [Appendix](IA/Appendix.lean) `lemma_one`; [Filtering](IA/Filtering.lean) `posterior_process`, `posterior_error` |
| Lemma 2 | [Objective](IA/Objective.lean) `static_objective` for every investment that depends on the observations; [GaussianChoice](IA/GaussianChoice.lean) `gaussian_decision` |
| Lemma 3 | [Main](IA/Main.lean) `ustar_optimal`, `lemma_three` |
| Proposition 1 | [Main](IA/Main.lean) `proposition_one`, `proposition_one_threshold` |
| Lemma 4 | [Main](IA/Main.lean) `lemma_four` |
| Corollary 1 | [StaticShape](IA/StaticShape.lean) `marginal_right_limit` |
| Corollary 2 | [StaticShape](IA/StaticShape.lean) `full_information`, `fullInfo_threshold`; [Main](IA/Main.lean) `corollary_two_condition` |
| Lemma 5 | [Main](IA/Main.lean) `lemma_five` |
| Proposition 2 | [StaticShape](IA/StaticShape.lean) `value_concave_positive`, `value_concave_no_fee`, `value_not_concave` |
| Corollary 3 | [Main](IA/Main.lean) `corollary_three`, **for κ ≥ 0**. See the note below. |
| Proposition 3 | [PriorMean](IA/PriorMean.lean) `value_falls_high`, `value_rises_low`, `value_vanishes_high`, `certainty_equivalent_limit` |
| Theorem 1 | [Main](IA/Main.lean) `theorem_one` |
| Corollary 4 | [StaticShape](IA/StaticShape.lean) `lumpiness` |
| Theorem 2 | [PriorMean](IA/PriorMean.lean) `static_properties`, `static_high_prior`, `static_distance_bound`; [Main](IA/Main.lean) `theorem_two_monotone`; [Paper](IA/Paper.lean) `theorem_two_limit` for part (iv) with F∞ |
| Value h and first contact | [Paper](IA/Paper.lean) `h_is_supremum`; [Main](IA/Main.lean) `dynamic_optimum`; [Optimal](IA/Optimal.lean) `firstContact_optimal`, `firstContact_earliest`, `value_attained` |
| Proposition 4 | [Paper](IA/Paper.lean) `proposition_four`; [Objective](IA/Objective.lean) `one_sided_iff` |
| Corollary 5 | [Paper](IA/Paper.lean) `corollary_five` |
| Theorem 3 | [Paper](IA/Paper.lean) `theorem_three` |
| Theorem 4 | [Paper](IA/Paper.lean) `value_monotone` |
| Lemma 6 | [StaticDynamic](IA/StaticDynamic.lean) `zero_dynamic_zero_static`; [Paper](IA/Paper.lean) `corollary_six` treats investment |
| Proposition 5 | [StaticDynamic](IA/StaticDynamic.lean) `exit_cost_order`, in units a = γRc |
| Theorem 5 | [Paper](IA/Paper.lean) `theorem_five`; [Contact](IA/Contact.lean) `expected_quantity_bounds` for q_A |
| Corollary 6 | [Paper](IA/Paper.lean) `corollary_six` |

## Section 4, comparison of investment choices

| Claim | Lean statement in [Capped](IA/Capped.lean) |
|---|---|
| Two fixed investment levels | `fixed_indifference`, `fixed_investment_step` |
| Unrestricted investment | `unrestricted_wait`, `unrestricted_policy` |
| Investment cap | `capped_stops`, `capped_continues`, `capped_asymmetry`, `capped_range_nonempty` |
| Constant cost of delay | `delay_limit` |

## Online Appendix

| Result | Lean statement |
|---|---|
| Lemma OA.1 | [Appendix](IA/Appendix.lean) `iid_signal_limit`, joint convergence in distribution at a fixed quantity |
| Lemma OA.2 | [Appendix](IA/Appendix.lean) `predictive_signal`, `predictive_noise`. After the change of units Lemma 1 applies. |
| Lemma OA.3 | [Objective](IA/Objective.lean) `static_objective`, `static_closed_form` with K = R(κ − cq² − F) |
| Lemma OA.4, Proposition OA.1 | [Quadratic](IA/Quadratic.lean) `quadValue_deriv`, `quadValue_concave`, `quadValue_concave_no_fee` |
| Theorem OA.1 | [Quadratic](IA/Quadratic.lean) `quad_static_properties` |
| Theorem OA.2 | [Objective](IA/Objective.lean) `quadratic_comparative_statics` |
| Corollary OA.1 | [StaticShape](IA/StaticShape.lean) `value_near_zero`, `infoValue_zero` |
| Corollary OA.2 | [StaticShape](IA/StaticShape.lean) `full_information` |
| Lemma OA.5 | [Paper](IA/Paper.lean) `value_monotone` |

## Notes for the paper

- **Corollary 3 assumes κ ≥ 0.** The condition is needed. For κ < 0 the claim can fail. [AtZero](IA/AtZero.lean) `negative_wealth_example` has θ̂₀ = R, s₀ = 1, q = 3, R = 2, κ = −1, F = 0 and c = log(10/9)/6. The value is positive and increasing in γ at γ = 1.
- **Lemma 5, unfavorable prior.** For θ̂₀ < R the proof gives c_CH ≤ s₀/(4γR), which is stronger than the printed bound s₀/(2γR).
- **Theorem 2(iii) and Theorem OA.1(iii)** hold for every prior mean, with q* the least optimum. The printed restriction to favorable priors is not needed.

## Outside the formal proofs

- The dynamic problem starts from the reduced payoff g in equation (6). Its equality with the optimal conditional utility is proved at each deterministic quantity, not separately at random stopping quantities. The paper gives that step before equation (6) by optional sampling.
- Under the quadratic cost and the investment cap, the statements compare bounded stopping rules.
- The variational inequality (7) and the generator formulas are not used and are not formalized as a differential system.
- The functional limit for the whole signal path after Lemma OA.1, the clinical trial mapping, the calibration, tables, figures and simulations are not formalized. The three-period example in OA.1 is covered only by the inequalities in [Discrete](IA/Discrete.lean).
- Mathlib at this revision has no construction of Brownian motion, so its existence is taken as known.

## Earlier modules

Asymmetry, BoundaryProof, Comparison, Crossing, Envelope, FiniteExit, GridLimit, GridSnell, HighBelief, Stopping and TerminalTail contain conditional statements from earlier releases. Some are still used. Their explicit hypotheses are not needed for the results in the tables above. The [supplementary note](supplement/StoppingProofs.pdf) describes an earlier analytical route.
