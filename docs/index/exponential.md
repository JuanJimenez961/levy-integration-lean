# Doléans–Dade exponentials and integral equations

[All topics](../../README.md#complete-declaration-index)

Names omit the leading `LevyIntegration.` namespace. Links open the declaration in its source file.

## [DoleansDade.Approximation](../../LevyIntegration/DoleansDade/Approximation.lean)

Simultaneous approximation of the exponential and its logarithm.

- **Results** · [`Noise.retained_positive`](../../LevyIntegration/DoleansDade/Approximation.lean#L19) · [`Noise.ddClock_limit`](../../LevyIntegration/DoleansDade/Approximation.lean#L26) · [`Noise.RealPredictable.ddLog_adapted`](../../LevyIntegration/DoleansDade/Approximation.lean#L40) · [`Noise.RealPredictable.ddLog_approximation`](../../LevyIntegration/DoleansDade/Approximation.lean#L51)

## [DoleansDade.Basic](../../LevyIntegration/DoleansDade/Basic.lean)

The logarithmic bound and fixed-time compensation.

- **Results** · [`logGap_zero`](../../LevyIntegration/DoleansDade/Basic.lean#L21) · [`logGap_nonneg`](../../LevyIntegration/DoleansDade/Basic.lean#L23) · [`logGap_le_half_sq`](../../LevyIntegration/DoleansDade/Basic.lean#L26) · [`measurable_logGap`](../../LevyIntegration/DoleansDade/Basic.lean#L32) · [`Noise.ddCorrection_bound`](../../LevyIntegration/DoleansDade/Basic.lean#L48) · [`Noise.exists_doleansDade`](../../LevyIntegration/DoleansDade/Basic.lean#L63) · [`Noise.CompensatedL2.doleansDade_log`](../../LevyIntegration/DoleansDade/Basic.lean#L71)
- **Definitions and types** · [`logGap`](../../LevyIntegration/DoleansDade/Basic.lean#L19) · [`Noise.ddCorrection`](../../LevyIntegration/DoleansDade/Basic.lean#L41) · [`Noise.doleansDade`](../../LevyIntegration/DoleansDade/Basic.lean#L45)

## [DoleansDade.Equation](../../LevyIntegration/DoleansDade/Equation.lean)

The local stochastic integral equation for the exponential.

- **Results** · [`Noise.RealPredictable.doleansDade_equation`](../../LevyIntegration/DoleansDade/Equation.lean#L84)
- **Definitions and types** · [`Noise.SolvesDD`](../../LevyIntegration/DoleansDade/Equation.lean#L80)
- **Private proofs** · [`Noise.ddGradient_limit`](../../LevyIntegration/DoleansDade/Equation.lean#L20) · [`Noise.ddGradient_agreement`](../../LevyIntegration/DoleansDade/Equation.lean#L52)

## [DoleansDade.Exponential](../../LevyIntegration/DoleansDade/Exponential.lean)

The additive exponential correction and the Doléans–Dade multiplier.

- **Results** · [`exp_remainder_factor`](../../LevyIntegration/DoleansDade/Exponential.lean#L20) · [`Noise.RealPredictable.ito_exp`](../../LevyIntegration/DoleansDade/Exponential.lean#L33)

## [DoleansDade.Finite](../../LevyIntegration/DoleansDade/Finite.lean)

Integral equation at a fixed cutoff by a finite-variation chain rule.

- **Results** · [`Noise.ddLog_left`](../../LevyIntegration/DoleansDade/Finite.lean#L25) · [`Noise.leftEval_bound`](../../LevyIntegration/DoleansDade/Finite.lean#L36) · [`Noise.ddRawLog_equation`](../../LevyIntegration/DoleansDade/Finite.lean#L50)
- **Definitions and types** · [`Noise.ddLog`](../../LevyIntegration/DoleansDade/Finite.lean#L19) · [`Noise.ddRawLog`](../../LevyIntegration/DoleansDade/Finite.lean#L22)

## [DoleansDade.Inverse](../../LevyIntegration/DoleansDade/Inverse.lean)

Logarithmic inversion on intervals bounded away from zero.

- **Results** · [`Noise.IsLocalMarkedIntegral.locality`](../../LevyIntegration/DoleansDade/Inverse.lean#L19) · [`Noise.logTest_exists`](../../LevyIntegration/DoleansDade/Inverse.lean#L33) · [`Noise.dd_left_transfer`](../../LevyIntegration/DoleansDade/Inverse.lean#L60) · [`Noise.dd_jump_transfer`](../../LevyIntegration/DoleansDade/Inverse.lean#L69) · [`Noise.dd_inverse_on_interval`](../../LevyIntegration/DoleansDade/Inverse.lean#L95)
- **Private proofs** · [`Noise.lower_left`](../../LevyIntegration/DoleansDade/Inverse.lean#L86)

## [DoleansDade.Log](../../LevyIntegration/DoleansDade/Log.lean)

Log–Poisson identity simultaneously at every time.

- **Results** · [`Noise.RealPredictable.centered_all_times`](../../LevyIntegration/DoleansDade/Log.lean#L19) · [`Noise.RealPredictable.doleansDade_log_process`](../../LevyIntegration/DoleansDade/Log.lean#L44)

## [DoleansDade.Process](../../LevyIntegration/DoleansDade/Process.lean)

The càdlàg exponential and its jump rule.

- **Results** · [`SimpleSample.path_product`](../../LevyIntegration/DoleansDade/Process.lean#L22) · [`Noise.RealPredictable.ddClock_integrable`](../../LevyIntegration/DoleansDade/Process.lean#L52) · [`Noise.RealPredictable.exists_doleansDade_process`](../../LevyIntegration/DoleansDade/Process.lean#L65)
- **Definitions and types** · [`Noise.ddClock`](../../LevyIntegration/DoleansDade/Process.lean#L46) · [`Noise.ddProcess`](../../LevyIntegration/DoleansDade/Process.lean#L49)

## [DoleansDade.Product](../../LevyIntegration/DoleansDade/Product.lean)

Absolute convergence and the product over mark times.

- **Results** · [`ddFactor_eq`](../../LevyIntegration/DoleansDade/Product.lean#L18) · [`ddFactor_bound`](../../LevyIntegration/DoleansDade/Product.lean#L22) · [`ddFactor_hasProd`](../../LevyIntegration/DoleansDade/Product.lean#L27) · [`SimpleSample.ddProduct`](../../LevyIntegration/DoleansDade/Product.lean#L40) · [`Noise.doleansDade_product`](../../LevyIntegration/DoleansDade/Product.lean#L53)
- **Definitions and types** · [`ddFactor`](../../LevyIntegration/DoleansDade/Product.lean#L16)

## [DoleansDade.Signed](../../LevyIntegration/DoleansDade/Signed.lean)

Signed jump products and their exact zero criterion.

- **Results** · [`ddFactor_signed`](../../LevyIntegration/DoleansDade/Signed.lean#L43) · [`ddPath_eq_zero_iff`](../../LevyIntegration/DoleansDade/Signed.lean#L70) · [`Noise.RealPredictable.exists_signed_product`](../../LevyIntegration/DoleansDade/Signed.lean#L77)
- **Definitions and types** · [`ddPath`](../../LevyIntegration/DoleansDade/Signed.lean#L67)
- **Private proofs** · [`ddFactor_local`](../../LevyIntegration/DoleansDade/Signed.lean#L21)

## [DoleansDade.Uniqueness](../../LevyIntegration/DoleansDade/Uniqueness.lean)

Indistinguishability of all solutions to the equation.

- **Results** · [`Noise.SolvesDD.paths`](../../LevyIntegration/DoleansDade/Uniqueness.lean#L19) · [`Noise.SolvesDD.unique`](../../LevyIntegration/DoleansDade/Uniqueness.lean#L113) · [`Noise.RealPredictable.exists_unique_doleansDade`](../../LevyIntegration/DoleansDade/Uniqueness.lean#L135)
- **Private proofs** · [`Noise.dense_inverse`](../../LevyIntegration/DoleansDade/Uniqueness.lean#L41) · [`Noise.continue_inverse`](../../LevyIntegration/DoleansDade/Uniqueness.lean#L69)

## [DoleansDade](../../LevyIntegration/DoleansDade.lean)

Doléans–Dade equation, uniqueness and signed jump products.


## [StochasticExponential.Adapted](../../LevyIntegration/StochasticExponential/Adapted.lean)

Adaptedness of the signed product and square summability of actual jumps.

- **Results** · [`Noise.realPath_cadlag`](../../LevyIntegration/StochasticExponential/Adapted.lean#L22) · [`Noise.realPath_left`](../../LevyIntegration/StochasticExponential/Adapted.lean#L28) · [`Noise.cadlag_of_realPath`](../../LevyIntegration/StochasticExponential/Adapted.lean#L33) · [`Noise.realPath_jumpProduct`](../../LevyIntegration/StochasticExponential/Adapted.lean#L50) · [`Noise.jumpProduct_adapted`](../../LevyIntegration/StochasticExponential/Adapted.lean#L71) · [`Noise.squareJumps_of_slices`](../../LevyIntegration/StochasticExponential/Adapted.lean#L98) · [`Noise.MixedBasis.IsProcess.squareJumps`](../../LevyIntegration/StochasticExponential/Adapted.lean#L123)
- **Definitions and types** · [`Noise.jumpProduct`](../../LevyIntegration/StochasticExponential/Adapted.lean#L46)
- **Private proofs** · [`Noise.measurable_limit`](../../LevyIntegration/StochasticExponential/Adapted.lean#L58)

## [StochasticExponential.Atomic](../../LevyIntegration/StochasticExponential/Atomic.lean)

Absolutely convergent products in time order.

- **Results** · [`Exponential.product_zero`](../../LevyIntegration/StochasticExponential/Atomic.lean#L29) · [`Exponential.product_subtype`](../../LevyIntegration/StochasticExponential/Atomic.lean#L32) · [`Exponential.product_hasSum`](../../LevyIntegration/StochasticExponential/Atomic.lean#L68) · [`Exponential.LocalSum.left`](../../LevyIntegration/StochasticExponential/Atomic.lean#L106) · [`Exponential.LocalSum.cadlag`](../../LevyIntegration/StochasticExponential/Atomic.lean#L118) · [`Exponential.LocalSum.equation`](../../LevyIntegration/StochasticExponential/Atomic.lean#L131)
- **Definitions and types** · [`Exponential.LocalSum`](../../LevyIntegration/StochasticExponential/Atomic.lean#L25) · [`Exponential.product`](../../LevyIntegration/StochasticExponential/Atomic.lean#L27)
- **Private proofs** · [`Exponential.finite_product`](../../LevyIntegration/StochasticExponential/Atomic.lean#L39) · [`Exponential.prod_bound`](../../LevyIntegration/StochasticExponential/Atomic.lean#L57) · [`Exponential.bound_indicator`](../../LevyIntegration/StochasticExponential/Atomic.lean#L100)

## [StochasticExponential.Colored](../../LevyIntegration/StochasticExponential/Colored.lean)

The stochastic exponential for spatially colored Gaussian noise.

- **Results** · [`Noise.GaussianWhite.color_lag`](../../LevyIntegration/StochasticExponential/Colored.lean#L25) · [`Noise.GaussianWhite.convolvable_lag`](../../LevyIntegration/StochasticExponential/Colored.lean#L30) · [`Noise.GaussianWhite.solvesColored_iff`](../../LevyIntegration/StochasticExponential/Colored.lean#L41) · [`Noise.GaussianWhite.IsColoredProcess.exponential_equation`](../../LevyIntegration/StochasticExponential/Colored.lean#L51) · [`Noise.GaussianWhite.SolvesColoredExponential.unique`](../../LevyIntegration/StochasticExponential/Colored.lean#L57) · [`Noise.GaussianWhite.exists_unique_colored_exponential`](../../LevyIntegration/StochasticExponential/Colored.lean#L62)
- **Definitions and types** · [`Noise.GaussianWhite.SolvesColoredExponential`](../../LevyIntegration/StochasticExponential/Colored.lean#L36)

## [StochasticExponential.Components](../../LevyIntegration/StochasticExponential/Components.lean)

The signed stochastic exponential with separate jump and Gaussian integrands.

- **Results** · [`Noise.signedExponential_formula`](../../LevyIntegration/StochasticExponential/Components.lean#L26) · [`Noise.GaussianWhite.primitive_density`](../../LevyIntegration/StochasticExponential/Components.lean#L57) · [`Noise.GaussianWhite.PairProcess.zero`](../../LevyIntegration/StochasticExponential/Components.lean#L82) · [`Noise.GaussianWhite.PairProcess.squareJumps`](../../LevyIntegration/StochasticExponential/Components.lean#L84) · [`Noise.GaussianWhite.PairProcess.density`](../../LevyIntegration/StochasticExponential/Components.lean#L102) · [`Noise.GaussianWhite.PairProcess.multiplier_adapted`](../../LevyIntegration/StochasticExponential/Components.lean#L108) · [`Noise.GaussianWhite.PairProcess.exponential_adapted`](../../LevyIntegration/StochasticExponential/Components.lean#L116) · [`Noise.GaussianWhite.PairProcess.correction`](../../LevyIntegration/StochasticExponential/Components.lean#L122) · [`Noise.GaussianWhite.PairProcess.multiplier_cadlag`](../../LevyIntegration/StochasticExponential/Components.lean#L133) · [`Noise.GaussianWhite.PairProcess.exponential_cadlag`](../../LevyIntegration/StochasticExponential/Components.lean#L141) · [`Noise.GaussianWhite.PairProcess.formula`](../../LevyIntegration/StochasticExponential/Components.lean#L147)
- **Definitions and types** · [`Noise.signedExponential`](../../LevyIntegration/StochasticExponential/Components.lean#L23) · [`Noise.GaussianWhite.pairHalfDensity`](../../LevyIntegration/StochasticExponential/Components.lean#L89) · [`Noise.GaussianWhite.pairMultiplier`](../../LevyIntegration/StochasticExponential/Components.lean#L92) · [`Noise.GaussianWhite.pairExponential`](../../LevyIntegration/StochasticExponential/Components.lean#L98)

## [StochasticExponential.Correction](../../LevyIntegration/StochasticExponential/Correction.lean)

Exponential correction for a continuous bracket on an atomless clock.

- **Results** · [`Exponential.correction_zero`](../../LevyIntegration/StochasticExponential/Correction.lean#L25) · [`Exponential.LocalDensity.continuous`](../../LevyIntegration/StochasticExponential/Correction.lean#L30) · [`Exponential.LocalDensity.left`](../../LevyIntegration/StochasticExponential/Correction.lean#L33) · [`Exponential.LocalDensity.weight`](../../LevyIntegration/StochasticExponential/Correction.lean#L37) · [`Exponential.LocalDensity.correction_limit`](../../LevyIntegration/StochasticExponential/Correction.lean#L64) · [`Exponential.LocalDensity.drift_limit`](../../LevyIntegration/StochasticExponential/Correction.lean#L110)
- **Definitions and types** · [`Exponential.LocalDensity`](../../LevyIntegration/StochasticExponential/Correction.lean#L20) · [`Exponential.correction`](../../LevyIntegration/StochasticExponential/Correction.lean#L23)
- **Private proofs** · [`Exponential.continuous_slope`](../../LevyIntegration/StochasticExponential/Correction.lean#L49) · [`Exponential.exp_difference`](../../LevyIntegration/StochasticExponential/Correction.lean#L56)

## [StochasticExponential.Equation](../../LevyIntegration/StochasticExponential/Equation.lean)

The Doléans–Dade integral equation with signed jumps and continuous noise.

- **Results** · [`Noise.MixedBasis.solves_pair_iff`](../../LevyIntegration/StochasticExponential/Equation.lean#L31) · [`Noise.MixedBasis.SolvesExponential.initial`](../../LevyIntegration/StochasticExponential/Equation.lean#L44) · [`Noise.MixedBasis.SolvesExponential.adapted`](../../LevyIntegration/StochasticExponential/Equation.lean#L47) · [`Noise.MixedBasis.SolvesExponential.cadlag`](../../LevyIntegration/StochasticExponential/Equation.lean#L50) · [`Noise.MixedBasis.IsProcess.doleansDade_equation`](../../LevyIntegration/StochasticExponential/Equation.lean#L55)
- **Definitions and types** · [`Noise.MixedBasis.SolvesExponential`](../../LevyIntegration/StochasticExponential/Equation.lean#L26)

## [StochasticExponential.Jump](../../LevyIntegration/StochasticExponential/Jump.lean)

The signed stochastic exponential with no auxiliary Gaussian data.

- **Results** · [`Noise.IsIntegralProcess.initial`](../../LevyIntegration/StochasticExponential/Jump.lean#L20) · [`Noise.IsIntegralProcess.squareJumps`](../../LevyIntegration/StochasticExponential/Jump.lean#L26) · [`Noise.IsIntegralProcess.jumpExponential_eq`](../../LevyIntegration/StochasticExponential/Jump.lean#L34) · [`Noise.IsIntegralProcess.weight`](../../LevyIntegration/StochasticExponential/Jump.lean#L49)
- **Definitions and types** · [`Noise.jumpExponential`](../../LevyIntegration/StochasticExponential/Jump.lean#L31) · [`Noise.SolvesJumpExponential`](../../LevyIntegration/StochasticExponential/Jump.lean#L57)

## [StochasticExponential.JumpEquation](../../LevyIntegration/StochasticExponential/JumpEquation.lean)

Signed equation driven by a general pure-jump Lévy integral with drift.

- **Results** · [`Noise.IsIntegralProcess.jump_equation`](../../LevyIntegration/StochasticExponential/JumpEquation.lean#L37)
- **Private proofs** · [`Noise.jump_exp_driver`](../../LevyIntegration/StochasticExponential/JumpEquation.lean#L19)

## [StochasticExponential.JumpSolution](../../LevyIntegration/StochasticExponential/JumpSolution.lean)

Uniqueness for pure-jump Lévy drivers with arbitrary signed jumps.

- **Results** · [`Noise.SolvesJumpExponential.unique`](../../LevyIntegration/StochasticExponential/JumpSolution.lean#L21) · [`Noise.exists_unique_jump_exponential`](../../LevyIntegration/StochasticExponential/JumpSolution.lean#L84)

## [StochasticExponential.Lebesgue](../../LevyIntegration/StochasticExponential/Lebesgue.lean)

Left and right grid weights against an atomless clock.

- **Results** · [`Exponential.ae_left`](../../LevyIntegration/StochasticExponential/Lebesgue.lean#L20) · [`Exponential.primitive_zero`](../../LevyIntegration/StochasticExponential/Lebesgue.lean#L45) · [`Exponential.primitive_diff`](../../LevyIntegration/StochasticExponential/Lebesgue.lean#L48) · [`Exponential.primitive_continuous`](../../LevyIntegration/StochasticExponential/Lebesgue.lean#L56) · [`Exponential.density_limit`](../../LevyIntegration/StochasticExponential/Lebesgue.lean#L77)
- **Definitions and types** · [`Exponential.primitive`](../../LevyIntegration/StochasticExponential/Lebesgue.lean#L43)

## [StochasticExponential.Pair](../../LevyIntegration/StochasticExponential/Pair.lean)

Covariation and jumps of the driver and a solution.

- **Results** · [`Noise.MixedBasis.SolvesExponential.pair_left`](../../LevyIntegration/StochasticExponential/Pair.lean#L33) · [`Noise.MixedBasis.SolvesExponential.slice_linear`](../../LevyIntegration/StochasticExponential/Pair.lean#L47) · [`Noise.MixedBasis.SolvesExponential.pair_zero`](../../LevyIntegration/StochasticExponential/Pair.lean#L59) · [`Noise.GaussianWhite.SolvesPairExponential.pair_process`](../../LevyIntegration/StochasticExponential/Pair.lean#L83) · [`Noise.GaussianWhite.SolvesPairExponential.pair_right`](../../LevyIntegration/StochasticExponential/Pair.lean#L89) · [`Noise.GaussianWhite.SolvesPairExponential.pair_jumps`](../../LevyIntegration/StochasticExponential/Pair.lean#L96) · [`Noise.GaussianWhite.SolvesPairExponential.pair_density`](../../LevyIntegration/StochasticExponential/Pair.lean#L108) · [`Noise.GaussianWhite.SolvesPairExponential.zero_gradient`](../../LevyIntegration/StochasticExponential/Pair.lean#L127)
- **Definitions and types** · [`Noise.MixedBasis.SolvesExponential.pair`](../../LevyIntegration/StochasticExponential/Pair.lean#L26) · [`Noise.MixedBasis.SolvesExponential.fields`](../../LevyIntegration/StochasticExponential/Pair.lean#L29)

## [StochasticExponential.PairEquation](../../LevyIntegration/StochasticExponential/PairEquation.lean)

The signed equation with different jump and Gaussian fields.

- **Results** · [`Noise.GaussianWhite.SolvesPairExponential.initial`](../../LevyIntegration/StochasticExponential/PairEquation.lean#L29) · [`Noise.GaussianWhite.SolvesPairExponential.adapted`](../../LevyIntegration/StochasticExponential/PairEquation.lean#L34) · [`Noise.GaussianWhite.SolvesPairExponential.cadlag`](../../LevyIntegration/StochasticExponential/PairEquation.lean#L40) · [`Noise.GaussianWhite.PairProcess.doleansDade_equation`](../../LevyIntegration/StochasticExponential/PairEquation.lean#L98)
- **Definitions and types** · [`Noise.GaussianWhite.SolvesPairExponential`](../../LevyIntegration/StochasticExponential/PairEquation.lean#L24)
- **Private proofs** · [`Noise.GaussianWhite.exp_driver`](../../LevyIntegration/StochasticExponential/PairEquation.lean#L50) · [`Noise.GaussianWhite.exp_sums`](../../LevyIntegration/StochasticExponential/PairEquation.lean#L62)
- **Private definitions** · [`Noise.GaussianWhite.expField`](../../LevyIntegration/StochasticExponential/PairEquation.lean#L47)

## [StochasticExponential.PairSolution](../../LevyIntegration/StochasticExponential/PairSolution.lean)

Uniqueness through negative and vanishing jump factors.

- **Results** · [`Noise.GaussianWhite.SolvesPairExponential.jumps`](../../LevyIntegration/StochasticExponential/PairSolution.lean#L23) · [`Noise.GaussianWhite.SolvesPairExponential.transformed`](../../LevyIntegration/StochasticExponential/PairSolution.lean#L45) · [`Noise.GaussianWhite.SolvesPairExponential.unique`](../../LevyIntegration/StochasticExponential/PairSolution.lean#L70) · [`Noise.GaussianWhite.exists_unique_pair_doleansDade`](../../LevyIntegration/StochasticExponential/PairSolution.lean#L81)

## [StochasticExponential.PairWeights](../../LevyIntegration/StochasticExponential/PairWeights.lean)

Left limits as simultaneous weights on the two integrands.

- **Results** · [`Noise.GaussianWhite.PairProcess.congr_fields`](../../LevyIntegration/StochasticExponential/PairWeights.lean#L22) · [`Noise.GaussianWhite.PairProcess.weight`](../../LevyIntegration/StochasticExponential/PairWeights.lean#L32) · [`Noise.GaussianWhite.PairProcess.integral_of_sums`](../../LevyIntegration/StochasticExponential/PairWeights.lean#L49)

## [StochasticExponential.Process](../../LevyIntegration/StochasticExponential/Process.lean)

The signed stochastic exponential of a mixed Lévy integral.

- **Results** · [`Noise.MixedBasis.IsProcess.initial`](../../LevyIntegration/StochasticExponential/Process.lean#L24) · [`Noise.MixedBasis.IsProcess.density`](../../LevyIntegration/StochasticExponential/Process.lean#L39) · [`Noise.MixedBasis.IsProcess.multiplier_adapted`](../../LevyIntegration/StochasticExponential/Process.lean#L45) · [`Noise.MixedBasis.IsProcess.exponential_adapted`](../../LevyIntegration/StochasticExponential/Process.lean#L50) · [`Noise.MixedBasis.IsProcess.correction`](../../LevyIntegration/StochasticExponential/Process.lean#L55) · [`Noise.MixedBasis.IsProcess.multiplier_cadlag`](../../LevyIntegration/StochasticExponential/Process.lean#L61) · [`Noise.MixedBasis.IsProcess.exponential_cadlag`](../../LevyIntegration/StochasticExponential/Process.lean#L66) · [`Noise.MixedBasis.IsProcess.formula`](../../LevyIntegration/StochasticExponential/Process.lean#L71)
- **Definitions and types** · [`Noise.MixedBasis.halfDensity`](../../LevyIntegration/StochasticExponential/Process.lean#L26) · [`Noise.MixedBasis.multiplier`](../../LevyIntegration/StochasticExponential/Process.lean#L29) · [`Noise.MixedBasis.stochasticExponential`](../../LevyIntegration/StochasticExponential/Process.lean#L35)

## [StochasticExponential.Reduction](../../LevyIntegration/StochasticExponential/Reduction.lean)

Reduction of the two Itô identities to signed jump equations.

- **Results** · [`Exponential.left_comp`](../../LevyIntegration/StochasticExponential/Reduction.lean#L17) · [`Exponential.direct_decomposition`](../../LevyIntegration/StochasticExponential/Reduction.lean#L24) · [`Exponential.left_reduced`](../../LevyIntegration/StochasticExponential/Reduction.lean#L56) · [`Exponential.reverse_decomposition`](../../LevyIntegration/StochasticExponential/Reduction.lean#L81)
- **Definitions and types** · [`Exponential.reduced`](../../LevyIntegration/StochasticExponential/Reduction.lean#L54)
- **Private proofs** · [`Exponential.reverse_correction`](../../LevyIntegration/StochasticExponential/Reduction.lean#L60)

## [StochasticExponential.Rule](../../LevyIntegration/StochasticExponential/Rule.lean)

Product rule with a signed jump factor and an exponential correction.

- **Results** · [`Exponential.left_mul`](../../LevyIntegration/StochasticExponential/Rule.lean#L28) · [`Exponential.left_one`](../../LevyIntegration/StochasticExponential/Rule.lean#L32) · [`Exponential.Decomposition.rule`](../../LevyIntegration/StochasticExponential/Rule.lean#L37) · [`Exponential.reverse_rule`](../../LevyIntegration/StochasticExponential/Rule.lean#L68) · [`Exponential.residual_eq`](../../LevyIntegration/StochasticExponential/Rule.lean#L100) · [`Exponential.forward_rule`](../../LevyIntegration/StochasticExponential/Rule.lean#L107)
- **Definitions and types** · [`Exponential.Decomposition`](../../LevyIntegration/StochasticExponential/Rule.lean#L25) · [`Exponential.growth`](../../LevyIntegration/StochasticExponential/Rule.lean#L95) · [`Exponential.residual`](../../LevyIntegration/StochasticExponential/Rule.lean#L97)

## [StochasticExponential.Series](../../LevyIntegration/StochasticExponential/Series.lean)

Increments given by an absolutely convergent series of atoms.

- **Results** · [`Exponential.LocalSum.atomic`](../../LevyIntegration/StochasticExponential/Series.lean#L21) · [`Exponential.Atomic.sum`](../../LevyIntegration/StochasticExponential/Series.lean#L27) · [`Exponential.Atomic.localSum`](../../LevyIntegration/StochasticExponential/Series.lean#L31) · [`Exponential.Atomic.increment`](../../LevyIntegration/StochasticExponential/Series.lean#L37) · [`Exponential.LocalSum.norm`](../../LevyIntegration/StochasticExponential/Series.lean#L50) · [`Exponential.LocalSum.of_subtype`](../../LevyIntegration/StochasticExponential/Series.lean#L56) · [`Exponential.LocalSum.mul_left`](../../LevyIntegration/StochasticExponential/Series.lean#L63) · [`Exponential.atomic_of_dense`](../../LevyIntegration/StochasticExponential/Series.lean#L77)
- **Definitions and types** · [`Exponential.Atomic`](../../LevyIntegration/StochasticExponential/Series.lean#L18)

## [StochasticExponential.Solution](../../LevyIntegration/StochasticExponential/Solution.lean)

Existence and uniqueness of the stochastic exponential on the whole time axis.

- **Results** · [`Noise.MixedBasis.SolvesExponential.jumps`](../../LevyIntegration/StochasticExponential/Solution.lean#L25) · [`Noise.MixedBasis.SolvesExponential.transformed`](../../LevyIntegration/StochasticExponential/Solution.lean#L32) · [`Noise.MixedBasis.SolvesExponential.unique`](../../LevyIntegration/StochasticExponential/Solution.lean#L41) · [`Noise.MixedBasis.exists_unique_doleansDade`](../../LevyIntegration/StochasticExponential/Solution.lean#L49)

## [StochasticExponential.Tagged](../../LevyIntegration/StochasticExponential/Tagged.lean)

Weighted increments of a series of jumps.

- **Results** · [`Exponential.cells_telescope`](../../LevyIntegration/StochasticExponential/Tagged.lean#L27) · [`Exponential.cadlag_bound`](../../LevyIntegration/StochasticExponential/Tagged.lean#L32) · [`Exponential.Atomic.tagged`](../../LevyIntegration/StochasticExponential/Tagged.lean#L66)
- **Definitions and types** · [`Exponential.cells`](../../LevyIntegration/StochasticExponential/Tagged.lean#L24)
- **Private proofs** · [`Exponential.Atomic.cells_eq`](../../LevyIntegration/StochasticExponential/Tagged.lean#L38)

## [StochasticExponential.Tests](../../LevyIntegration/StochasticExponential/Tests.lean)

The two smooth test functions for the stochastic exponential.

- **Results** · [`Exponential.direct_smooth`](../../LevyIntegration/StochasticExponential/Tests.lean#L19) · [`Exponential.direct_derivative`](../../LevyIntegration/StochasticExponential/Tests.lean#L23) · [`Exponential.direct_hessian`](../../LevyIntegration/StochasticExponential/Tests.lean#L29) · [`Exponential.reverseTest_smooth`](../../LevyIntegration/StochasticExponential/Tests.lean#L40) · [`Exponential.reverse_derivative`](../../LevyIntegration/StochasticExponential/Tests.lean#L54) · [`Exponential.reverse_hessian`](../../LevyIntegration/StochasticExponential/Tests.lean#L61) · [`Exponential.reverse_residual`](../../LevyIntegration/StochasticExponential/Tests.lean#L76)
- **Definitions and types** · [`Exponential.direct`](../../LevyIntegration/StochasticExponential/Tests.lean#L17) · [`Exponential.reverseTest`](../../LevyIntegration/StochasticExponential/Tests.lean#L38)
- **Private proofs** · [`Exponential.reverse_hasFDerivAt`](../../LevyIntegration/StochasticExponential/Tests.lean#L47)
- **Private definitions** · [`Exponential.a`](../../LevyIntegration/StochasticExponential/Tests.lean#L44) · [`Exponential.b`](../../LevyIntegration/StochasticExponential/Tests.lean#L45)

## [StochasticExponential.Truncation](../../LevyIntegration/StochasticExponential/Truncation.lean)

Approximating signed jump products by observable grid products.

- **Results** · [`Exponential.SquareJumps.factors`](../../LevyIntegration/StochasticExponential/Truncation.lean#L32) · [`Exponential.product_eq_zero_iff`](../../LevyIntegration/StochasticExponential/Truncation.lean#L35) · [`Exponential.gridProduct_limit`](../../LevyIntegration/StochasticExponential/Truncation.lean#L43) · [`Exponential.continuous_cutFactor`](../../LevyIntegration/StochasticExponential/Truncation.lean#L83) · [`Exponential.cutFactor_limit`](../../LevyIntegration/StochasticExponential/Truncation.lean#L87) · [`Exponential.uncut_limit`](../../LevyIntegration/StochasticExponential/Truncation.lean#L97)
- **Definitions and types** · [`Exponential.pathDelta`](../../LevyIntegration/StochasticExponential/Truncation.lean#L25) · [`Exponential.factors`](../../LevyIntegration/StochasticExponential/Truncation.lean#L27) · [`Exponential.SquareJumps`](../../LevyIntegration/StochasticExponential/Truncation.lean#L29) · [`Exponential.gridProduct`](../../LevyIntegration/StochasticExponential/Truncation.lean#L40) · [`Exponential.cut`](../../LevyIntegration/StochasticExponential/Truncation.lean#L79) · [`Exponential.cutFactor`](../../LevyIntegration/StochasticExponential/Truncation.lean#L81)

## [StochasticExponential.Uniqueness](../../LevyIntegration/StochasticExponential/Uniqueness.lean)

Uniqueness of the signed linear jump equation.

- **Results** · [`Exponential.LocalSum.unique`](../../LevyIntegration/StochasticExponential/Uniqueness.lean#L98)
- **Private proofs** · [`Exponential.small_tail`](../../LevyIntegration/StochasticExponential/Uniqueness.lean#L23) · [`Exponential.vanish`](../../LevyIntegration/StochasticExponential/Uniqueness.lean#L48)

## [StochasticExponential.Weights](../../LevyIntegration/StochasticExponential/Weights.lean)

Scalar predictable weights and their left-endpoint sums.

- **Results** · [`Noise.lag_predictable`](../../LevyIntegration/StochasticExponential/Weights.lean#L23) · [`Noise.lag_eval`](../../LevyIntegration/StochasticExponential/Weights.lean#L27) · [`Noise.upTo_congr_path`](../../LevyIntegration/StochasticExponential/Weights.lean#L32) · [`Noise.IntegralLaws.scalar_sums`](../../LevyIntegration/StochasticExponential/Weights.lean#L42) · [`Noise.lag_exp`](../../LevyIntegration/StochasticExponential/Weights.lean#L63) · [`Noise.MixedBasis.IsProcess.weight`](../../LevyIntegration/StochasticExponential/Weights.lean#L82) · [`Noise.MixedBasis.IsProcess.integral_of_sums`](../../LevyIntegration/StochasticExponential/Weights.lean#L89) · [`Noise.MixedBasis.IsProcess.congr_field`](../../LevyIntegration/StochasticExponential/Weights.lean#L100) · [`Noise.MixedBasis.IsProcess.weight_local`](../../LevyIntegration/StochasticExponential/Weights.lean#L108)
- **Definitions and types** · [`Noise.lag`](../../LevyIntegration/StochasticExponential/Weights.lean#L20)

## [StochasticExponential.White](../../LevyIntegration/StochasticExponential/White.lean)

The continuous exponential and scalar integration for Gaussian drivers.

- **Results** · [`Noise.GaussianWhite.IsProcess.weight`](../../LevyIntegration/StochasticExponential/White.lean#L24) · [`Noise.GaussianWhite.no_factors`](../../LevyIntegration/StochasticExponential/White.lean#L31) · [`Noise.GaussianWhite.continuous_change`](../../LevyIntegration/StochasticExponential/White.lean#L42) · [`Noise.GaussianWhite.exponential_eq`](../../LevyIntegration/StochasticExponential/White.lean#L57) · [`Noise.GaussianWhite.exponential_pos`](../../LevyIntegration/StochasticExponential/White.lean#L62) · [`Noise.GaussianWhite.discount_adapted`](../../LevyIntegration/StochasticExponential/White.lean#L67) · [`Noise.GaussianWhite.IsProcess.discount_rule`](../../LevyIntegration/StochasticExponential/White.lean#L70) · [`Noise.GaussianWhite.IsProcess.discount_continuous`](../../LevyIntegration/StochasticExponential/White.lean#L79)
- **Definitions and types** · [`Noise.GaussianWhite.discount`](../../LevyIntegration/StochasticExponential/White.lean#L51) · [`Noise.GaussianWhite.exponential`](../../LevyIntegration/StochasticExponential/White.lean#L53) · [`Noise.GaussianWhite.SolvesExponential`](../../LevyIntegration/StochasticExponential/White.lean#L87)

## [StochasticExponential.WhiteEquation](../../LevyIntegration/StochasticExponential/WhiteEquation.lean)

The Gaussian exponential solves its stochastic integral equation.

- **Results** · [`Noise.GaussianWhite.IsProcess.exponential_equation`](../../LevyIntegration/StochasticExponential/WhiteEquation.lean#L38)
- **Private proofs** · [`Noise.GaussianWhite.exp_driver`](../../LevyIntegration/StochasticExponential/WhiteEquation.lean#L23)

## [StochasticExponential.WhiteSolution](../../LevyIntegration/StochasticExponential/WhiteSolution.lean)

Uniqueness of the Gaussian exponential up to indistinguishability.

- **Results** · [`Noise.GaussianWhite.SolvesExponential.adapted`](../../LevyIntegration/StochasticExponential/WhiteSolution.lean#L25) · [`Noise.GaussianWhite.SolvesExponential.continuous`](../../LevyIntegration/StochasticExponential/WhiteSolution.lean#L30) · [`Noise.GaussianWhite.SolvesExponential.unique`](../../LevyIntegration/StochasticExponential/WhiteSolution.lean#L36) · [`Noise.GaussianWhite.exists_unique_exponential`](../../LevyIntegration/StochasticExponential/WhiteSolution.lean#L99)

## [StochasticExponential](../../LevyIntegration/StochasticExponential.lean)

Collects the imports for this topic.
