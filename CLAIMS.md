# Claim register

The [v2.2 run log](Lean-check-v2.2.txt) records a successful build, axiom audit and replay of IA and its ten modules. This register lists the Lean declarations that support each result and the steps that still require written arguments. The [index](checks/theorems.csv) gives the file and line for each declaration.

## Main manuscript

| Printed result | Source declarations | Mathematical inputs or steps still outside Lean |
|---|---|---|
| Lemma 1 | [Model](IA/Model.lean) · variance_pos, variance_split, precision, update, linear_filter | Gaussian likelihood, conditional independence, innovation Brownian motion, extension to random observations |
| Lemma 2 | [Model](IA/Model.lean) · ce_gap, holding_unique, conditional_optimum, optimal_exponent | Conditional normal MGF reduction. The strict comparison for every distinct feasible holding is given after that reduction. |
| Lemma 3 | [Model](IA/Model.lean) · gaussian_square, optimal_exponent | Integrating the truncated Gaussian, the zero branch and the resulting H and J |
| Proposition 1 | [Static](IA/Static.lean) · gain_formula, gain_positive | Substitution of the model-specific H and H(0) |
| Lemma 4 | [Static](IA/Static.lean) · marginal | H′ = −sJ/2 and the density cancellation. The derivative theorem uses a locally affine cost. |
| Corollary 1 | [Static](IA/Static.lean) · marginal_at_equal, marginal | All three right limits of H and J, including the equality case |
| Corollary 2 | [Static](IA/Static.lean) · full_info, zero_cost_strict | Normal tail limits. Infinite information is an extended limit of finite decisions. |
| Lemma 5 | [Static](IA/Static.lean) · choke | The equivalence uses boundedness of the slope set. Positivity, numerical bounds and strictness for adverse priors remain analytic. |
| Proposition 2 | [Static](IA/Static.lean) · curvature, j_to_curvature | J′ inequality, derivative identities, strict concavity from the curvature sign, endpoint and negative-prior cases |
| Corollary 3 | [Static](IA/Static.lean) · risk_derivative, risk_sign | Identify H and H(0) as independent of risk aversion and apply the derivative test on the positive-gain set. |
| Proposition 3 | [Static](IA/Static.lean) · gross_ce_bound | Lower bound on H, differentiation in the prior, Gaussian asymptotics and both limits |
| Theorem 1 | [Static](IA/Static.lean) · static_exists | Supply upper semicontinuity on a compact interval and domination by v(0) outside it. Selection of the least maximizer is in the written proof. |
| Corollary 4 | [Static](IA/Static.lean) · fixed_jump, lumpy | From the jump or negative right slope to a nonempty exclusion interval |
| Theorem 2 | [Static](IA/Static.lean) · rank_scale, demand, strict_demand, static_gap | Identify log-loss objective, strict derivative order, first-order condition and the tail estimate for the active high-prior limit |
| Proposition 4 | [Stopping](IA/Stopping.lean) · before_horizon, horizon_positive, active_generator, positive_exit_gain, strict_continuation, stop_far, loss_to_stop, lower_region. [Asymmetry](IA/Asymmetry.lean) · lower_boundary, terminal_stop | Filtering, Itô and optional sampling, uniform integrability, optimal first contact, joint continuity, interior gain, moment inequalities and exit expansion. See also the alternative finite estimate below. |
| Corollary 5 | [Comparison](IA/Comparison.lean) · quantity_bounds, high_prior | Derive F∞ from symmetric exposure, establish entry and bound the early stopping probability using reflection or the terminal tail. |
| Theorem 3 | [Stopping](IA/Stopping.lean) · payoff_order, cost_order, value_order, stop_inclusion, earlier_stop. [Comparison](IA/Comparison.lean) · rule_order | Normalize by the sunk factor, construct a common horizon and identify the earliest optimal rule for the coupled process. |
| Theorem 4 | [Stopping](IA/Stopping.lean) · payoff_order, value_order. [Comparison](IA/Comparison.lean) · rule_order | Derive the parameter-specific pointwise ordering and admissible common family. |
| Lemma 6 | [Comparison](IA/Comparison.lean) · zero_quantity, nonentry | Identify an embedded deterministic rule and the common no-information holding. |
| Proposition 5 | [Comparison](IA/Comparison.lean) · exit_bounds, nonentry | Prove set inclusion and membership at the high-cost endpoint in the stochastic model. |
| Theorem 5 | [Comparison](IA/Comparison.lean) · high_prior, static_cut, survival_bound, comparison. [Static](IA/Static.lean) · static_gap | For the original route supply the reflection formula and survival event. Both routes require the entry implication, strict derivative order, FOC and tail limits. The zero-static case requires no survival estimate. |
| Corollary 6 | [Comparison](IA/Comparison.lean) · investment_gap | Derive the L¹ error bounds and their decay from the common Brownian coupling. |

## Online Appendix

| Printed result | Source declarations | Remaining steps |
|---|---|---|
| Lemma OA.1 | [Model](IA/Model.lean) · linear_filter, update | Iteration and the joint central limit theorem |
| Lemma OA.2 | [Model](IA/Model.lean) · predictive | Transformed observation law and the full conditional decomposition |
| Lemma OA.3 | [Model](IA/Model.lean) · gaussian_square | Same integration as Lemma 3 with quadratic cost |
| Lemma OA.4 | [Static](IA/Static.lean) · marginal | Local affine derivative only. The quadratic chain rule is outside this Lean proof. |
| Proposition OA.1 | [Static](IA/Static.lean) · curvature, j_to_curvature | Apply with the second derivative of the quadratic cost and extend to zero when F = 0. |
| Theorem OA.1 | [Static](IA/Static.lean) · rank_scale, demand, strict_demand | Positive root existence and strict concavity of the reduced problem |
| Theorem OA.2 | [Stopping](IA/Stopping.lean) · quadratic_extra, cost_order, stop_inclusion, earlier_stop | Finite-horizon truncation and first contact for nonlinear cost |
| Corollary OA.1 | [Static](IA/Static.lean) · fixed_jump, no_jump | Right limit of H at zero |
| Corollary OA.2 | [Static](IA/Static.lean) · full_info, zero_cost_strict | Limit and strict improvement over no entry |
| Lemma OA.5 | [Stopping](IA/Stopping.lean) · value_order | Monotone reward and common-innovation coupling |

The capped and binary alternatives use [Model](IA/Model.lean) · binary_threshold, capped_hinges and delay. The tilted martingale and the stopping bounds under the changed measure still need formalization. The tree uses [Discrete](IA/Discrete.lean) · beta_two, beta_three, tree_dominance, tangent_numbers, tangent_lower and discrete_strict. The distributional interpretation, convex tangent argument and stopping probabilities are in OA.1. The calibration, simulations and figures have no Lean certification.

## Original boundary argument

In [Asymmetry](IA/Asymmetry.lean), fix a precision below the horizon. Write a = γRc, s = s_q, S = s_Q, T = Q − q. For a known distance d meeting the bound in the paper, the theorem takes a moment inequality for the value at R − d, an attainable small-exit expansion at R for each positive asymmetry k, and strict continuation above R. It also needs continuity and monotonicity of h, exercise dominance, a flat g below R and its normalization. The script chooses k, derives the sign at R, obtains contact at R − d and extracts the lower boundary by compactness. None of these assumptions establishes the filtering model or constructs the Snell envelope. They must be discharged before treating the result as an end-to-end theorem of the model.

## Alternative stopping argument in the second release

The [supplementary note](supplement/StoppingProofs.pdf) gives an independent analytical route for the baseline. The original proofs remain in the paper. The 21 additional declarations below are part of the same successful build as the earlier 66. The final column identifies mathematical premises still needed for the model.

| Note and paper result | Source declarations | Remaining steps |
|---|---|---|
| §1, Proposition 4 | [BoundaryProof](IA/BoundaryProof.lean) · log_after_horizon, one_step_stop | Derive the Gaussian expectation, show the supermartingale property, justify truncation and prove the positive-belief interior estimate from the fourth moment. |
| §2, Proposition 4 at R | [FiniteExit](IA/FiniteExit.lean) · exit_point, exit_moment, exp_relief, relief_bound, finite_gain. [BoundaryProof](IA/BoundaryProof.lean) · choose_exit | Construct the admissible capped exit with positive expected duration. Supply sampled mean, sampled variance and integrated utility estimates. The parameter choice takes e = η and lets both decrease together. |
| §3, Proposition 4 below R | [FiniteExit](IA/FiniteExit.lean) · hit_point, sampled_variance, stop_from_rules. [BoundaryProof](IA/BoundaryProof.lean) · boundary_from_rules | Establish the hitting event, martingale cross term and clock bounds. Assemble the rule-level inequalities for all bounded rules and feasible exits. Identify h with the supremum, prove its regularity and the interior result. |
| §3, sampling and first contact | [Envelope](IA/Envelope.lean) · grid_sampling, sampling_limit, envelope_contact, optimal_contacts, first_contact_limit | The library sampling invocation is for natural-number time. Prove grid approximation and convergence in the model. Construct the continuous-time envelope, prove contact measurability, and justify stopped expectation equality at first contact or the limiting bounds. |
| §4, Theorem 5(ii) and Corollary 5 | [TerminalTail](IA/TerminalTail.lean) · early_tail_point, normal_half, terminal_lower, comparison_from_terminal | Identify the stopped Gaussian law, CDF, terminal event, contact policy and entry. Supply strict derivative order, the optimum condition and the high-prior limit. The early-stop probability estimate needed for Corollary 6 is given in the note. |

The new route removes the need for an exit expansion, a generalized change-of-variable theorem at the kink and the reflection principle for these comparisons. It does not verify the obstacle PDE, the capped extension or the simulations. The discrete sampling and conditional expectation calls use Mathlib directly. No unproved continuous-time result has been registered as an axiom.
