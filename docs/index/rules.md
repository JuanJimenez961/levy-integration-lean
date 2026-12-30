# Daniell means, regularity and stochastic calculus for simple rules

[All topics](../../README.md#complete-declaration-index)

Names omit the leading `LevyIntegration.` namespace. Links open the declaration in its source file.

## [DaniellCalculus.Adapted](../../LevyIntegration/DaniellCalculus/Adapted.lean)

Adaptedness and predictability of the continuous covariation process.

- **Results** · [`Noise.matrixBracket_adapted`](../../LevyIntegration/DaniellCalculus/Adapted.lean#L33) · [`Noise.matrixBracket_predictable`](../../LevyIntegration/DaniellCalculus/Adapted.lean#L66)
- **Private proofs** · [`Noise.measurable_taggedGrid`](../../LevyIntegration/DaniellCalculus/Adapted.lean#L22)

## [DaniellCalculus.Atoms](../../LevyIntegration/DaniellCalculus/Atoms.lean)

The atomless part of a quadratic variation measure.

- **Results** · [`Ito.atomPoints_countable`](../../LevyIntegration/DaniellCalculus/Atoms.lean#L19) · [`Ito.hasSum_atoms`](../../LevyIntegration/DaniellCalculus/Atoms.lean#L39) · [`Ito.SquareClock.split`](../../LevyIntegration/DaniellCalculus/Atoms.lean#L73)
- **Definitions and types** · [`Ito.atomPoints`](../../LevyIntegration/DaniellCalculus/Atoms.lean#L17) · [`Ito.diffuse`](../../LevyIntegration/DaniellCalculus/Atoms.lean#L23) · [`Ito.SquareClock.continuousMeasure`](../../LevyIntegration/DaniellCalculus/Atoms.lean#L65)
- **Instances** · [`Ito.instIsLocallyFiniteMeasureRealDiffuse`](../../LevyIntegration/DaniellCalculus/Atoms.lean#L25) · [`Ito.instNullSingletonClassRealDiffuse`](../../LevyIntegration/DaniellCalculus/Atoms.lean#L30) · [`Ito.SquareClock.instIsLocallyFiniteMeasureRealContinuousMeasure`](../../LevyIntegration/DaniellCalculus/Atoms.lean#L67) · [`Ito.SquareClock.instNullSingletonClassRealContinuousMeasure`](../../LevyIntegration/DaniellCalculus/Atoms.lean#L70)

## [DaniellCalculus.Bracket](../../LevyIntegration/DaniellCalculus/Bracket.lean)

Continuous bracket processes for the full time axis.

- **Results** · [`Ito.Bracket.entry_zero`](../../LevyIntegration/DaniellCalculus/Bracket.lean#L26) · [`Ito.Bracket.entry_continuous`](../../LevyIntegration/DaniellCalculus/Bracket.lean#L29) · [`Ito.Bracket.continuous`](../../LevyIntegration/DaniellCalculus/Bracket.lean#L34) · [`Ito.Bracket.variation`](../../LevyIntegration/DaniellCalculus/Bracket.lean#L39) · [`Ito.Bracket.Represents.positive`](../../LevyIntegration/DaniellCalculus/Bracket.lean#L59) · [`Ito.Bracket.Represents.unique`](../../LevyIntegration/DaniellCalculus/Bracket.lean#L72)
- **Definitions and types** · [`Ito.Bracket.entry`](../../LevyIntegration/DaniellCalculus/Bracket.lean#L20) · [`Ito.Bracket.process`](../../LevyIntegration/DaniellCalculus/Bracket.lean#L23) · [`Ito.Bracket.Represents`](../../LevyIntegration/DaniellCalculus/Bracket.lean#L54)

## [DaniellCalculus.Density](../../LevyIntegration/DaniellCalculus/Density.lean)

A common atomless clock for finitely many diffuse measures.

- **Results** · [`Ito.nullSingleton_sum`](../../LevyIntegration/DaniellCalculus/Density.lean#L23) · [`Ito.clockDensity_integrable`](../../LevyIntegration/DaniellCalculus/Density.lean#L32) · [`Ito.clockDensity_integral`](../../LevyIntegration/DaniellCalculus/Density.lean#L39) · [`Ito.Bracket.integral_polarize`](../../LevyIntegration/DaniellCalculus/Density.lean#L74)
- **Definitions and types** · [`Ito.clockDensity`](../../LevyIntegration/DaniellCalculus/Density.lean#L29) · [`Ito.Bracket`](../../LevyIntegration/DaniellCalculus/Density.lean#L47) · [`Ito.Bracket.restrict`](../../LevyIntegration/DaniellCalculus/Density.lean#L57) · [`Ito.Bracket.polarize`](../../LevyIntegration/DaniellCalculus/Density.lean#L66)
- **Instances** · [`Ito.Bracket.instInhabited`](../../LevyIntegration/DaniellCalculus/Density.lean#L60)

## [DaniellCalculus.Equation](../../LevyIntegration/DaniellCalculus/Equation.lean)

The Doléans–Dade equation over a Daniell rule.

- **Results** · [`Noise.SimpleRule.SolvesExponential.initial`](../../LevyIntegration/DaniellCalculus/Equation.lean#L31) · [`Noise.SimpleRule.SolvesExponential.adapted`](../../LevyIntegration/DaniellCalculus/Equation.lean#L34) · [`Noise.SimpleRule.SolvesExponential.cadlag`](../../LevyIntegration/DaniellCalculus/Equation.lean#L40) · [`Noise.SimpleRule.SolvesExponential.unique`](../../LevyIntegration/DaniellCalculus/Equation.lean#L49)
- **Definitions and types** · [`Noise.SimpleRule.SolvesExponential`](../../LevyIntegration/DaniellCalculus/Equation.lean#L26)

## [DaniellCalculus.Exit](../../LevyIntegration/DaniellCalculus/Exit.lean)

First exit from a bounded interval along a right-continuous process.

- **Results** · [`Noise.SimpleRule.firstExit_lt`](../../LevyIntegration/DaniellCalculus/Exit.lean#L36) · [`Noise.SimpleRule.firstExit_stopping`](../../LevyIntegration/DaniellCalculus/Exit.lean#L40) · [`Noise.SimpleRule.firstExit_lt_of_gt`](../../LevyIntegration/DaniellCalculus/Exit.lean#L54) · [`Noise.SimpleRule.firstExit_lower`](../../LevyIntegration/DaniellCalculus/Exit.lean#L63) · [`Noise.SimpleRule.firstExit_upper`](../../LevyIntegration/DaniellCalculus/Exit.lean#L77) · [`Noise.SimpleRule.eventually_firstExit_lt`](../../LevyIntegration/DaniellCalculus/Exit.lean#L87) · [`Noise.SimpleRule.firstExit_vanish`](../../LevyIntegration/DaniellCalculus/Exit.lean#L96) · [`Noise.SimpleRule.zero_of_stopped_limit`](../../LevyIntegration/DaniellCalculus/Exit.lean#L107)
- **Definitions and types** · [`Noise.SimpleRule.firstExit`](../../LevyIntegration/DaniellCalculus/Exit.lean#L30)

## [DaniellCalculus.Increasing](../../LevyIntegration/DaniellCalculus/Increasing.lean)

A single increasing quadratic variation with the correct jumps.

- **Results** · [`Ito.squareClock_of_prefix`](../../LevyIntegration/DaniellCalculus/Increasing.lean#L28) · [`Ito.squareClock_ae`](../../LevyIntegration/DaniellCalculus/Increasing.lean#L45) · [`Noise.SimpleRule.IsProcess.squareClock`](../../LevyIntegration/DaniellCalculus/Increasing.lean#L71)
- **Definitions and types** · [`Ito.SquareClock`](../../LevyIntegration/DaniellCalculus/Increasing.lean#L21) · [`Ito.SquareClock.stieltjes`](../../LevyIntegration/DaniellCalculus/Increasing.lean#L58)

## [DaniellCalculus.Ito](../../LevyIntegration/DaniellCalculus/Ito.lean)

Jacod–Shiryaev formula starting from a space-time Daniell rule.

- **Results** · [`Noise.SimpleRule.Regular.gradient`](../../LevyIntegration/DaniellCalculus/Ito.lean#L29) · [`Noise.SimpleRule.Regular.ito_process`](../../LevyIntegration/DaniellCalculus/Ito.lean#L46) · [`Noise.SimpleRule.Regular.ito_of_fields`](../../LevyIntegration/DaniellCalculus/Ito.lean#L62)

## [DaniellCalculus.Matrix](../../LevyIntegration/DaniellCalculus/Matrix.lean)

The continuous bracket from the variations of coordinates and pairwise sums.

- **Results** · [`Ito.MatrixClocks.jump_sum`](../../LevyIntegration/DaniellCalculus/Matrix.lean#L41) · [`Ito.MatrixClocks.polarized`](../../LevyIntegration/DaniellCalculus/Matrix.lean#L60)
- **Definitions and types** · [`Ito.MatrixClocks`](../../LevyIntegration/DaniellCalculus/Matrix.lean#L20) · [`Ito.MatrixClocks.measures`](../../LevyIntegration/DaniellCalculus/Matrix.lean#L27) · [`Ito.MatrixClocks.bracket`](../../LevyIntegration/DaniellCalculus/Matrix.lean#L58)
- **Instances** · [`Ito.MatrixClocks.instIsLocallyFiniteMeasureRealMeasures`](../../LevyIntegration/DaniellCalculus/Matrix.lean#L31) · [`Ito.MatrixClocks.instNullSingletonClassRealMeasures`](../../LevyIntegration/DaniellCalculus/Matrix.lean#L35)

## [DaniellCalculus.NodeLimits](../../LevyIntegration/DaniellCalculus/NodeLimits.lean)

What the unweighted prefix limit determines pathwise.

- **Results** · [`Ito.PrefixLimit.moving`](../../LevyIntegration/DaniellCalculus/NodeLimits.lean#L27) · [`Ito.PrefixLimit.monotone`](../../LevyIntegration/DaniellCalculus/NodeLimits.lean#L43) · [`Ito.PrefixLimit.jump`](../../LevyIntegration/DaniellCalculus/NodeLimits.lean#L56)
- **Definitions and types** · [`Ito.PrefixLimit`](../../LevyIntegration/DaniellCalculus/NodeLimits.lean#L18)
- **Private proofs** · [`Ito.PrefixLimit.upper_nodes`](../../LevyIntegration/DaniellCalculus/NodeLimits.lean#L34)

## [DaniellCalculus.Positive](../../LevyIntegration/DaniellCalculus/Positive.lean)

Positive semidefiniteness of all continuous covariation increments.

- **Results** · [`Ito.PositiveMatrix.limit`](../../LevyIntegration/DaniellCalculus/Positive.lean#L26) · [`Ito.PositiveMatrix.sum`](../../LevyIntegration/DaniellCalculus/Positive.lean#L35) · [`Ito.PositiveMatrix.rank_one`](../../LevyIntegration/DaniellCalculus/Positive.lean#L48) · [`Ito.PositiveMatrix.grid`](../../LevyIntegration/DaniellCalculus/Positive.lean#L60) · [`Ito.HasRawCovariationAlong.positive_increment`](../../LevyIntegration/DaniellCalculus/Positive.lean#L76)
- **Definitions and types** · [`Ito.PositiveMatrix`](../../LevyIntegration/DaniellCalculus/Positive.lean#L20)

## [DaniellCalculus.Prefix](../../LevyIntegration/DaniellCalculus/Prefix.lean)

Predictable left sums stopped at any grid node.

- **Results** · [`Noise.SimpleRule.IsProcess.prefix`](../../LevyIntegration/DaniellCalculus/Prefix.lean#L66) · [`Noise.SimpleRule.qsum_leftSum`](../../LevyIntegration/DaniellCalculus/Prefix.lean#L74)
- **Definitions and types** · [`Noise.SimpleRule.leftStep`](../../LevyIntegration/DaniellCalculus/Prefix.lean#L27) · [`Noise.SimpleRule.leftSum`](../../LevyIntegration/DaniellCalculus/Prefix.lean#L30)
- **Private proofs** · [`Noise.SimpleRule.upTo_leftStep`](../../LevyIntegration/DaniellCalculus/Prefix.lean#L35)

## [DaniellCalculus.ProductRule](../../LevyIntegration/DaniellCalculus/ProductRule.lean)

Recovering a Daniell integral from the stochastic product rule.

- **Results** · [`Noise.SimpleRule.IsProcess.congr_field`](../../LevyIntegration/DaniellCalculus/ProductRule.lean#L29) · [`Noise.SimpleRule.IsProcess.integral_of_sums`](../../LevyIntegration/DaniellCalculus/ProductRule.lean#L44) · [`Noise.SimpleRule.IsProcess.exp_driver`](../../LevyIntegration/DaniellCalculus/ProductRule.lean#L58) · [`Noise.SimpleRule.IsProcess.exp_sums`](../../LevyIntegration/DaniellCalculus/ProductRule.lean#L74)
- **Definitions and types** · [`Noise.SimpleRule.expField`](../../LevyIntegration/DaniellCalculus/ProductRule.lean#L55)

## [DaniellCalculus.Raw](../../LevyIntegration/DaniellCalculus/Raw.lean)

Automatic raw quadratic covariation of regular Daniell integrals.

- **Results** · [`Noise.SimpleRule.IsProcess.add`](../../LevyIntegration/DaniellCalculus/Raw.lean#L26) · [`Noise.SimpleRule.IsProcess.variation`](../../LevyIntegration/DaniellCalculus/Raw.lean#L35) · [`Noise.SimpleRule.Regular.exists_bracket`](../../LevyIntegration/DaniellCalculus/Raw.lean#L47)

## [DaniellCalculus.Riemann](../../LevyIntegration/DaniellCalculus/Riemann.lean)

Uniform approximation of the integral with a left-limit multiplier.

- **Results** · [`Noise.SimpleRule.IsProcess.exists_lag`](../../LevyIntegration/DaniellCalculus/Riemann.lean#L25) · [`Noise.SimpleRule.IsProcess.step_integral`](../../LevyIntegration/DaniellCalculus/Riemann.lean#L41) · [`Noise.SimpleRule.IsProcess.step_process`](../../LevyIntegration/DaniellCalculus/Riemann.lean#L47) · [`Noise.SimpleRule.IsProcess.step_mean`](../../LevyIntegration/DaniellCalculus/Riemann.lean#L61) · [`Noise.SimpleRule.IsProcess.left_sums_ucp`](../../LevyIntegration/DaniellCalculus/Riemann.lean#L93)

## [DaniellCalculus.Signed](../../LevyIntegration/DaniellCalculus/Signed.lean)

The signed product of an integral against a regular Daniell rule.

- **Results** · [`Noise.SimpleRule.IsProcess.squareJumps`](../../LevyIntegration/DaniellCalculus/Signed.lean#L30) · [`Noise.SimpleRule.discountRate_local`](../../LevyIntegration/DaniellCalculus/Signed.lean#L49) · [`Noise.SimpleRule.multiplier_eq`](../../LevyIntegration/DaniellCalculus/Signed.lean#L53) · [`Noise.SimpleRule.IsProcess.multiplier_adapted`](../../LevyIntegration/DaniellCalculus/Signed.lean#L66) · [`Noise.SimpleRule.IsProcess.multiplier_cadlag`](../../LevyIntegration/DaniellCalculus/Signed.lean#L75) · [`Noise.SimpleRule.IsProcess.doleansDade_formula`](../../LevyIntegration/DaniellCalculus/Signed.lean#L84)
- **Definitions and types** · [`Noise.SimpleRule.multiplier`](../../LevyIntegration/DaniellCalculus/Signed.lean#L40) · [`Noise.SimpleRule.doleansDade`](../../LevyIntegration/DaniellCalculus/Signed.lean#L44) · [`Noise.SimpleRule.discountRate`](../../LevyIntegration/DaniellCalculus/Signed.lean#L47)

## [DaniellCalculus.Solution](../../LevyIntegration/DaniellCalculus/Solution.lean)

Existence and uniqueness of the stochastic exponential, including singular clocks.

- **Results** · [`Noise.SimpleRule.IsProcess.doleansDade_equation`](../../LevyIntegration/DaniellCalculus/Solution.lean#L31) · [`Noise.SimpleRule.Regular.exists_unique_doleansDade`](../../LevyIntegration/DaniellCalculus/Solution.lean#L47)

## [DaniellCalculus.Tagged](../../LevyIntegration/DaniellCalculus/Tagged.lean)

Removing observable large increments from the raw matrix sums.

- **Results** · [`Ito.taggedGrid_limit`](../../LevyIntegration/DaniellCalculus/Tagged.lean#L39)
- **Definitions and types** · [`Ito.taggedGrid`](../../LevyIntegration/DaniellCalculus/Tagged.lean#L33) · [`Ito.taggedJump`](../../LevyIntegration/DaniellCalculus/Tagged.lean#L36)
- **Private proofs** · [`Ito.tag_converges`](../../LevyIntegration/DaniellCalculus/Tagged.lean#L20)

## [DaniellCalculus.Trim](../../LevyIntegration/DaniellCalculus/Trim.lean)

Recovering the continuous entries as iterated grid limits.

- **Results** · [`Ito.largeProduct_limit`](../../LevyIntegration/DaniellCalculus/Trim.lean#L29) · [`Ito.trim_eventually`](../../LevyIntegration/DaniellCalculus/Trim.lean#L39) · [`Ito.HasRawCovariationAlong.trim_limit`](../../LevyIntegration/DaniellCalculus/Trim.lean#L50) · [`Ito.HasRawCovariationAlong.small_limit`](../../LevyIntegration/DaniellCalculus/Trim.lean#L79) · [`Ito.HasRawCovariationAlong.entry_limit`](../../LevyIntegration/DaniellCalculus/Trim.lean#L92)
- **Definitions and types** · [`Ito.trim`](../../LevyIntegration/DaniellCalculus/Trim.lean#L21) · [`Ito.largeProduct`](../../LevyIntegration/DaniellCalculus/Trim.lean#L23) · [`Ito.smallProduct`](../../LevyIntegration/DaniellCalculus/Trim.lean#L26) · [`Ito.trimmedEntry`](../../LevyIntegration/DaniellCalculus/Trim.lean#L75)

## [DaniellCalculus.Uniqueness](../../LevyIntegration/DaniellCalculus/Uniqueness.lean)

Uniqueness by first exit and Daniell dominated convergence.

- **Results** · [`Noise.SimpleRule.LagBound.normalized`](../../LevyIntegration/DaniellCalculus/Uniqueness.lean#L31) · [`Noise.SimpleRule.IsProcess.zero_of_lag_bound`](../../LevyIntegration/DaniellCalculus/Uniqueness.lean#L75)
- **Definitions and types** · [`Noise.SimpleRule.LagBound`](../../LevyIntegration/DaniellCalculus/Uniqueness.lean#L27)

## [DaniellCalculus.Variation](../../LevyIntegration/DaniellCalculus/Variation.lean)

Quadratic variation of a general space-time Daniell integral.

- **Results** · [`Noise.SimpleRule.quadraticPath_cadlag`](../../LevyIntegration/DaniellCalculus/Variation.lean#L35) · [`Noise.SimpleRule.IsProcess.gridVariation`](../../LevyIntegration/DaniellCalculus/Variation.lean#L41) · [`Noise.SimpleRule.IsProcess.exists_variation`](../../LevyIntegration/DaniellCalculus/Variation.lean#L65)
- **Definitions and types** · [`Noise.SimpleRule.quadraticPath`](../../LevyIntegration/DaniellCalculus/Variation.lean#L31)

## [DaniellCalculus](../../LevyIntegration/DaniellCalculus.lean)

Quadratic variation, Itô calculus and stochastic exponentials for regular space-time Daniell rules.


## [Regularity.Bet](../../LevyIntegration/Regularity/Bet.lean)

Predictable trades on a single interval.

- **Results** · [`Noise.SimpleRule.IsProcess.trade`](../../LevyIntegration/Regularity/Bet.lean#L25) · [`Noise.SimpleRule.trade_bound`](../../LevyIntegration/Regularity/Bet.lean#L55)

## [Regularity.Bounded](../../LevyIntegration/Regularity/Bounded.lean)

Local boundedness on a deterministic dense set before regularization.

- **Results** · [`Noise.SimpleRule.IsProcess.bounded_dense`](../../LevyIntegration/Regularity/Bounded.lean#L24)

## [Regularity.Crossings](../../LevyIntegration/Regularity/Crossings.lean)

Finite upcrossing bounds.

- **Results** · [`Regularity.empty`](../../LevyIntegration/Regularity/Crossings.lean#L31) · [`Regularity.Proceeds.insert`](../../LevyIntegration/Regularity/Crossings.lean#L48) · [`Regularity.Tracks.cross`](../../LevyIntegration/Regularity/Crossings.lean#L67)
- **Definitions and types** · [`Regularity.Tracks`](../../LevyIntegration/Regularity/Crossings.lean#L21) · [`Regularity.Proceeds`](../../LevyIntegration/Regularity/Crossings.lean#L28)
- **Private proofs** · [`Regularity.extendAt_spec`](../../LevyIntegration/Regularity/Crossings.lean#L38)
- **Private definitions** · [`Regularity.extendAt`](../../LevyIntegration/Regularity/Crossings.lean#L35)

## [Regularity.Limit](../../LevyIntegration/Regularity/Limit.lean)

Dense one-sided limits from countably many upcrossing tests.

- **Results** · [`Regularity.Controlled.cannot_separate`](../../LevyIntegration/Regularity/Limit.lean#L25) · [`Regularity.Controlled.limit`](../../LevyIntegration/Regularity/Limit.lean#L36) · [`Regularity.right_neBot`](../../LevyIntegration/Regularity/Limit.lean#L52) · [`Regularity.right_limit`](../../LevyIntegration/Regularity/Limit.lean#L63) · [`Regularity.version_limit`](../../LevyIntegration/Regularity/Limit.lean#L71) · [`Regularity.version_cadlag`](../../LevyIntegration/Regularity/Limit.lean#L86)
- **Definitions and types** · [`Regularity.Controlled`](../../LevyIntegration/Regularity/Limit.lean#L18) · [`Regularity.version`](../../LevyIntegration/Regularity/Limit.lean#L61)

## [Regularity.Oscillation](../../LevyIntegration/Regularity/Oscillation.lean)

One-sided oscillation forces unbounded trading proceeds.

- **Results** · [`Regularity.points_dense`](../../LevyIntegration/Regularity/Oscillation.lean#L20) · [`Regularity.eventually_sample`](../../LevyIntegration/Regularity/Oscillation.lean#L23) · [`Regularity.oscillate_right`](../../LevyIntegration/Regularity/Oscillation.lean#L34) · [`Regularity.oscillate_left`](../../LevyIntegration/Regularity/Oscillation.lean#L57) · [`Regularity.oscillate`](../../LevyIntegration/Regularity/Oscillation.lean#L79)
- **Definitions and types** · [`Regularity.points`](../../LevyIntegration/Regularity/Oscillation.lean#L18)

## [Regularity.Process](../../LevyIntegration/Regularity/Process.lean)

Regularization of an arbitrary time-indexed Daniell integral.

- **Results** · [`Noise.SimpleRule.IsProcess.regularize`](../../LevyIntegration/Regularity/Process.lean#L35) · [`Noise.SimpleRule.IsProcess.cadlag`](../../LevyIntegration/Regularity/Process.lean#L57) · [`Noise.SimpleRule.process_criterion`](../../LevyIntegration/Regularity/Process.lean#L70) · [`Noise.SimpleRule.IsProcess.ucp_of_regular`](../../LevyIntegration/Regularity/Process.lean#L81)
- **Definitions and types** · [`Noise.SimpleRule.Regular`](../../LevyIntegration/Regularity/Process.lean#L30) · [`Noise.SimpleRule.LocallyIntegrable`](../../LevyIntegration/Regularity/Process.lean#L65)

## [Regularity.Right](../../LevyIntegration/Regularity/Right.lean)

The right limit is a version of the original process.

- **Results** · [`Noise.SimpleRule.IsProcess.right_in_measure`](../../LevyIntegration/Regularity/Right.lean#L41) · [`Noise.SimpleRule.IsProcess.controlled`](../../LevyIntegration/Regularity/Right.lean#L65) · [`Noise.SimpleRule.IsProcess.version_eq`](../../LevyIntegration/Regularity/Right.lean#L79)
- **Private proofs** · [`Noise.SimpleRule.right_cut`](../../LevyIntegration/Regularity/Right.lean#L27)

## [Regularity.Rules](../../LevyIntegration/Regularity/Rules.lean)

Locality and adaptedness for the concrete rules and their weights.

- **Results** · [`Noise.SimpleRule.regular_of_adapted`](../../LevyIntegration/Regularity/Rules.lean#L23) · [`Noise.SimpleRule.Regular.weighted`](../../LevyIntegration/Regularity/Rules.lean#L33) · [`Noise.SimpleRule.weighted_process_iff`](../../LevyIntegration/Regularity/Rules.lean#L44) · [`Noise.levyRule_process_iff`](../../LevyIntegration/Regularity/Rules.lean#L54) · [`Noise.levyRule_regular`](../../LevyIntegration/Regularity/Rules.lean#L59) · [`Noise.GaussianWhite.rule_process_iff`](../../LevyIntegration/Regularity/Rules.lean#L66) · [`Noise.GaussianWhite.regular`](../../LevyIntegration/Regularity/Rules.lean#L71) · [`Noise.MixedBasis.rule_process_iff`](../../LevyIntegration/Regularity/Rules.lean#L78) · [`Noise.MixedBasis.regular`](../../LevyIntegration/Regularity/Rules.lean#L83)

## [Regularity.Strategy](../../LevyIntegration/Regularity/Strategy.lean)

Predictable upcrossing strategies have tight gains.

- **Results** · [`Noise.SimpleRule.IsProcess.upcrossings`](../../LevyIntegration/Regularity/Strategy.lean#L77)
- **Private proofs** · [`Noise.SimpleRule.position_measurable`](../../LevyIntegration/Regularity/Strategy.lean#L29) · [`Noise.SimpleRule.credit_step`](../../LevyIntegration/Regularity/Strategy.lean#L39) · [`Noise.SimpleRule.update`](../../LevyIntegration/Regularity/Strategy.lean#L45) · [`Noise.SimpleRule.strategy`](../../LevyIntegration/Regularity/Strategy.lean#L58)
- **Private definitions** · [`Noise.SimpleRule.position`](../../LevyIntegration/Regularity/Strategy.lean#L26) · [`Noise.SimpleRule.credit`](../../LevyIntegration/Regularity/Strategy.lean#L35)

## [Regularity.Tight](../../LevyIntegration/Regularity/Tight.lean)

Tightness of integrals dominated by a single field.

- **Results** · [`Noise.SimpleRule.DaniellIntegrable.scale`](../../LevyIntegration/Regularity/Tight.lean#L26) · [`Noise.SimpleRule.Extension.tail`](../../LevyIntegration/Regularity/Tight.lean#L35) · [`Noise.SimpleRule.DaniellIntegrable.no_escape`](../../LevyIntegration/Regularity/Tight.lean#L59)

## [Regularity](../../LevyIntegration/Regularity.lean)

Càdlàg regularization from the Daniell hypotheses on simple fields.


## [Rules.Adapted](../../LevyIntegration/Rules/Adapted.lean)

Adaptedness from values on simple fields.

- **Results** · [`Noise.SimpleField.restrict_time`](../../LevyIntegration/Rules/Adapted.lean#L19) · [`Noise.SimpleRule.Extension.adapted_at`](../../LevyIntegration/Rules/Adapted.lean#L33) · [`Noise.SimpleRule.IsProcess.adapted`](../../LevyIntegration/Rules/Adapted.lean#L55)
- **Definitions and types** · [`Noise.SimpleRule.AdaptedOnSimple`](../../LevyIntegration/Rules/Adapted.lean#L29)

## [Rules.Basis](../../LevyIntegration/Rules/Basis.lean)

Order continuity for the Lévy, Gaussian and mixed simple rules.

- **Results** · [`Noise.levy_order_continuous`](../../LevyIntegration/Rules/Basis.lean#L20) · [`Noise.GaussianWhite.order_continuous`](../../LevyIntegration/Rules/Basis.lean#L26) · [`Noise.MixedBasis.order_continuous`](../../LevyIntegration/Rules/Basis.lean#L30) · [`Noise.MixedBasis.integrable_iff`](../../LevyIntegration/Rules/Basis.lean#L35)

## [Rules.Congruence](../../LevyIntegration/Rules/Congruence.lean)

Transport between rules with equivalent simple values.

- **Results** · [`Noise.SimpleRule.SameTests.mean`](../../LevyIntegration/Rules/Congruence.lean#L26) · [`Noise.SimpleRule.SameTests.outerMean`](../../LevyIntegration/Rules/Congruence.lean#L32) · [`Noise.SimpleRule.SameTests.integrable`](../../LevyIntegration/Rules/Congruence.lean#L36) · [`Noise.SimpleRule.SameTests.extension`](../../LevyIntegration/Rules/Congruence.lean#L40)
- **Definitions and types** · [`Noise.SimpleRule.SameTests`](../../LevyIntegration/Rules/Congruence.lean#L23)

## [Rules.Dominated](../../LevyIntegration/Rules/Dominated.lean)

Dominated convergence and solidity of the Daniell domain.

- **Results** · [`Noise.SimpleRule.DaniellIntegrable.dominated`](../../LevyIntegration/Rules/Dominated.lean#L25) · [`Noise.SimpleRule.DaniellIntegrable.approximation`](../../LevyIntegration/Rules/Dominated.lean#L48) · [`Noise.SimpleRule.DaniellIntegrable.mono`](../../LevyIntegration/Rules/Dominated.lean#L57) · [`Noise.SimpleRule.OrderContinuousOnSimple.closed`](../../LevyIntegration/Rules/Dominated.lean#L66)

## [Rules.Events](../../LevyIntegration/Rules/Events.lean)

Events of equality for a whole space-time sample.

- **Results** · [`Noise.SimpleRule.section_measurable`](../../LevyIntegration/Rules/Events.lean#L21) · [`Noise.SimpleRule.Extension.path_locality`](../../LevyIntegration/Rules/Events.lean#L28) · [`Noise.SimpleRule.Local.mean_le`](../../LevyIntegration/Rules/Events.lean#L36) · [`Noise.SimpleRule.Local.eventually_zero`](../../LevyIntegration/Rules/Events.lean#L52)

## [Rules.Extension](../../LevyIntegration/Rules/Extension.lean)

Algebra and convergence of extended integral values.

- **Results** · [`Noise.SimpleRule.extension_of_simple`](../../LevyIntegration/Rules/Extension.lean#L20) · [`Noise.SimpleRule.extension_zero`](../../LevyIntegration/Rules/Extension.lean#L29) · [`Noise.SimpleRule.Extension.aemeasurable`](../../LevyIntegration/Rules/Extension.lean#L32) · [`Noise.SimpleRule.Extension.congr`](../../LevyIntegration/Rules/Extension.lean#L36) · [`Noise.SimpleRule.Extension.sub`](../../LevyIntegration/Rules/Extension.lean#L40) · [`Noise.SimpleRule.Extension.add`](../../LevyIntegration/Rules/Extension.lean#L57) · [`Noise.SimpleRule.Extension.mean_bound`](../../LevyIntegration/Rules/Extension.lean#L64) · [`Noise.SimpleRule.Extension.tendsto_of_mean`](../../LevyIntegration/Rules/Extension.lean#L80)

## [Rules.Laws](../../LevyIntegration/Rules/Laws.lean)

From local simple tests to the stochastic calculus interface.

- **Results** · [`Noise.SimpleRule.Extension.local_zero`](../../LevyIntegration/Rules/Laws.lean#L27) · [`Noise.SimpleRule.Extension.locality`](../../LevyIntegration/Rules/Laws.lean#L40) · [`Noise.SimpleRule.laws`](../../LevyIntegration/Rules/Laws.lean#L52)
- **Definitions and types** · [`Noise.SimpleRule.Local`](../../LevyIntegration/Rules/Laws.lean#L23) · [`Noise.SimpleRule.Integral`](../../LevyIntegration/Rules/Laws.lean#L49)

## [Rules.Linear](../../LevyIntegration/Rules/Linear.lean)

Real linearity from subtraction and order continuity.

- **Results** · [`Noise.SimpleRule.Extension.int_smul`](../../LevyIntegration/Rules/Linear.lean#L21) · [`Noise.SimpleRule.DaniellIntegrable.smul`](../../LevyIntegration/Rules/Linear.lean#L32) · [`Noise.SimpleRule.Extension.rat_smul`](../../LevyIntegration/Rules/Linear.lean#L40) · [`Noise.SimpleRule.Extension.smul`](../../LevyIntegration/Rules/Linear.lean#L53) · [`Noise.SimpleRule.DaniellIntegrable.mul_bounded`](../../LevyIntegration/Rules/Linear.lean#L72) · [`Noise.SimpleRule.DaniellIntegrable.mul_simple`](../../LevyIntegration/Rules/Linear.lean#L79)

## [Rules.Localization](../../LevyIntegration/Rules/Localization.lean)

Localization of Daniell integrals without deterministic bounds.

- **Results** · [`Noise.SimpleRule.of_eventually_equal`](../../LevyIntegration/Rules/Localization.lean#L26) · [`Noise.SimpleRule.IsProcess.stoppedValue`](../../LevyIntegration/Rules/Localization.lean#L39) · [`Noise.SimpleRule.Regular.laws`](../../LevyIntegration/Rules/Localization.lean#L57)

## [Rules.Maximal](../../LevyIntegration/Rules/Maximal.lean)

Uniform convergence on compact intervals from a local Daniell mean.

- **Results** · [`Noise.SimpleRule.maximal_of_stopped`](../../LevyIntegration/Rules/Maximal.lean#L32) · [`Noise.SimpleRule.IsProcess.maximal`](../../LevyIntegration/Rules/Maximal.lean#L63) · [`Noise.SimpleRule.IsProcess.uniform_bound`](../../LevyIntegration/Rules/Maximal.lean#L75) · [`Noise.SimpleRule.IsProcess.ucp`](../../LevyIntegration/Rules/Maximal.lean#L86)

## [Rules.Operator](../../LevyIntegration/Rules/Operator.lean)

The integration operator and countable additivity in probability.

- **Results** · [`Noise.SimpleRule.extension_integralValue`](../../LevyIntegration/Rules/Operator.lean#L42) · [`Noise.SimpleRule.extension_integralLinear`](../../LevyIntegration/Rules/Operator.lean#L60) · [`Noise.SimpleRule.extension_finset_sum`](../../LevyIntegration/Rules/Operator.lean#L64) · [`Noise.SimpleRule.Extension.countably_additive`](../../LevyIntegration/Rules/Operator.lean#L75)
- **Definitions and types** · [`Noise.SimpleRule.integrableFields`](../../LevyIntegration/Rules/Operator.lean#L22) · [`Noise.SimpleRule.integralValue`](../../LevyIntegration/Rules/Operator.lean#L38) · [`Noise.SimpleRule.integralLinear`](../../LevyIntegration/Rules/Operator.lean#L47)

## [Rules.Pathwise](../../LevyIntegration/Rules/Pathwise.lean)

Random bounds for all local, order-continuous Daniell rules.

- **Results** · [`Noise.SimpleRule.DaniellIntegrable.of_pathDominated`](../../LevyIntegration/Rules/Pathwise.lean#L21) · [`Noise.SimpleRule.integral_laws`](../../LevyIntegration/Rules/Pathwise.lean#L40) · [`Noise.SimpleRule.DaniellIntegrable.path_limit`](../../LevyIntegration/Rules/Pathwise.lean#L46)

## [Rules.Process](../../LevyIntegration/Rules/Process.lean)

Time-indexed Daniell integrals and local associativity.

- **Results** · [`Noise.SimpleRule.IsProcess.integral`](../../LevyIntegration/Rules/Process.lean#L29) · [`Noise.SimpleRule.IsProcess.initial`](../../LevyIntegration/Rules/Process.lean#L32) · [`Noise.SimpleRule.IsProcess.unique`](../../LevyIntegration/Rules/Process.lean#L37) · [`Noise.SimpleRule.IsProcess.indistinguishable`](../../LevyIntegration/Rules/Process.lean#L40) · [`Noise.SimpleRule.IsProcess.associativity`](../../LevyIntegration/Rules/Process.lean#L45)
- **Definitions and types** · [`Noise.SimpleRule.IsProcess`](../../LevyIntegration/Rules/Process.lean#L25)

## [Rules.Scaling](../../LevyIntegration/Rules/Scaling.lean)

Scalar characterization of the Daniell domain for order-continuous rules.

- **Results** · [`Noise.SimpleRule.OrderContinuousOnSimple.of_scaling`](../../LevyIntegration/Rules/Scaling.lean#L53) · [`Noise.SimpleRule.DaniellIntegrable.scaling`](../../LevyIntegration/Rules/Scaling.lean#L73) · [`Noise.SimpleRule.OrderContinuousOnSimple.scaling_iff`](../../LevyIntegration/Rules/Scaling.lean#L99) · [`Noise.SimpleRule.OrderContinuousOnSimple.outer_scaling_iff`](../../LevyIntegration/Rules/Scaling.lean#L104) · [`Noise.daniell_scaling_iff`](../../LevyIntegration/Rules/Scaling.lean#L113)
- **Private proofs** · [`Noise.SimpleRule.large_tests`](../../LevyIntegration/Rules/Scaling.lean#L24)

## [Rules.Split](../../LevyIntegration/Rules/Split.lean)

Predictable splitting under pointwise domination.

- **Results** · [`Noise.Predictable.mul`](../../LevyIntegration/Rules/Split.lean#L19) · [`Noise.Predictable.div`](../../LevyIntegration/Rules/Split.lean#L23) · [`Noise.Predictable.abs`](../../LevyIntegration/Rules/Split.lean#L27) · [`Noise.SimpleField.abs`](../../LevyIntegration/Rules/Split.lean#L30) · [`Noise.SimpleRule.predictable_clip`](../../LevyIntegration/Rules/Split.lean#L43) · [`Noise.SimpleRule.clip_le`](../../LevyIntegration/Rules/Split.lean#L68) · [`Noise.SimpleRule.residual_le`](../../LevyIntegration/Rules/Split.lean#L73) · [`Noise.SimpleRule.clip_tendsto`](../../LevyIntegration/Rules/Split.lean#L80)
- **Definitions and types** · [`Noise.SimpleRule.clip`](../../LevyIntegration/Rules/Split.lean#L40)
- **Private proofs** · [`Noise.SimpleRule.split_real`](../../LevyIntegration/Rules/Split.lean#L50)

## [Rules.Squares](../../LevyIntegration/Rules/Squares.lean)

Square summability from the small-scalar limit of the Daniell mean.

- **Results** · [`Noise.SimpleRule.OrderContinuousOnSimple.sign_bound`](../../LevyIntegration/Rules/Squares.lean#L25) · [`Noise.SimpleRule.OrderContinuousOnSimple.series_bound`](../../LevyIntegration/Rules/Squares.lean#L49) · [`Noise.SimpleRule.OrderContinuousOnSimple.square_summable`](../../LevyIntegration/Rules/Squares.lean#L71) · [`Noise.SimpleRule.OrderContinuousOnSimple.series_limit`](../../LevyIntegration/Rules/Squares.lean#L95)

## [Rules.Stopping](../../LevyIntegration/Rules/Stopping.lean)

Stopping a local, order-continuous Daniell rule.

- **Results** · [`Noise.SimpleRule.IsProcess.sub`](../../LevyIntegration/Rules/Stopping.lean#L28) · [`Noise.SimpleRule.IsProcess.integrable_stop`](../../LevyIntegration/Rules/Stopping.lean#L34) · [`Noise.SimpleRule.IsProcess.stopped_countable`](../../LevyIntegration/Rules/Stopping.lean#L39) · [`Noise.SimpleRule.IsProcess.stopped`](../../LevyIntegration/Rules/Stopping.lean#L58) · [`Noise.SimpleRule.IsProcess.stopped_indistinguishable`](../../LevyIntegration/Rules/Stopping.lean#L83)

## [Rules.Tails](../../LevyIntegration/Rules/Tails.lean)

Uniform tail probabilities and the small-scalar limit.

- **Results** · [`Noise.SimpleRule.tail_criterion`](../../LevyIntegration/Rules/Tails.lean#L40) · [`Noise.SimpleRule.OrderContinuousOnSimple.bounded_iff`](../../LevyIntegration/Rules/Tails.lean#L73)
- **Private proofs** · [`Noise.SimpleRule.cap_split`](../../LevyIntegration/Rules/Tails.lean#L20)

## [Rules.Triangle](../../LevyIntegration/Rules/Triangle.lean)

Triangle inequality for Daniell means.

- **Results** · [`Noise.SimpleRule.value_zero`](../../LevyIntegration/Rules/Triangle.lean#L32) · [`Noise.SimpleRule.add`](../../LevyIntegration/Rules/Triangle.lean#L36) · [`Noise.SimpleRule.cap_le`](../../LevyIntegration/Rules/Triangle.lean#L41) · [`Noise.SimpleRule.cap_add_le`](../../LevyIntegration/Rules/Triangle.lean#L47) · [`Noise.SimpleRule.expected_cap_add`](../../LevyIntegration/Rules/Triangle.lean#L58) · [`Noise.SimpleRule.OrderContinuousOnSimple.mean_add_le`](../../LevyIntegration/Rules/Triangle.lean#L64) · [`Noise.SimpleRule.mean_zero`](../../LevyIntegration/Rules/Triangle.lean#L104) · [`Noise.SimpleRule.mean_neg`](../../LevyIntegration/Rules/Triangle.lean#L116) · [`Noise.SimpleRule.OrderContinuousOnSimple.mean_sub_le`](../../LevyIntegration/Rules/Triangle.lean#L119)
- **Definitions and types** · [`Noise.SimpleRule.OrderContinuousOnSimple`](../../LevyIntegration/Rules/Triangle.lean#L27)

## [Rules.Weight](../../LevyIntegration/Rules/Weight.lean)

Weighting an integral rule by an integrable predictable field.

- **Results** · [`Noise.SimpleRule.divide_test`](../../LevyIntegration/Rules/Weight.lean#L20) · [`Noise.SimpleRule.weighted_le`](../../LevyIntegration/Rules/Weight.lean#L52) · [`Noise.SimpleRule.weighted_continuous`](../../LevyIntegration/Rules/Weight.lean#L60) · [`Noise.SimpleRule.extension_weighted`](../../LevyIntegration/Rules/Weight.lean#L71) · [`Noise.SimpleRule.weighted_mean`](../../LevyIntegration/Rules/Weight.lean#L93) · [`Noise.SimpleRule.weighted_integrable_iff`](../../LevyIntegration/Rules/Weight.lean#L103) · [`Noise.SimpleRule.associativity`](../../LevyIntegration/Rules/Weight.lean#L115) · [`Noise.SimpleRule.scale_test`](../../LevyIntegration/Rules/Weight.lean#L122)
- **Definitions and types** · [`Noise.SimpleRule.weighted`](../../LevyIntegration/Rules/Weight.lean#L42)

## [Rules](../../LevyIntegration/Rules.lean)

Daniell extension, continuity, linearity and associativity for simple integral rules.
