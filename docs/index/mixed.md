# Mixed bases, separate integrands and maximal estimates

[All topics](../../README.md#complete-declaration-index)

Names omit the leading `LevyIntegration.` namespace. Links open the declaration in its source file.

## [Estimates.Combination](../../LevyIntegration/Estimates/Combination.lean)

Maximal moments for sums of integrals.

- **Results** · [`Noise.sum_power_bound`](../../LevyIntegration/Estimates/Combination.lean#L24) · [`Noise.runningSup_add`](../../LevyIntegration/Estimates/Combination.lean#L39) · [`Noise.maximal_add_le`](../../LevyIntegration/Estimates/Combination.lean#L46) · [`Noise.GaussianWhite.IsProcess.maximal_two`](../../LevyIntegration/Estimates/Combination.lean#L55) · [`Noise.gaussianConstant_ne_top`](../../LevyIntegration/Estimates/Combination.lean#L81) · [`Noise.GaussianWhite.IsProcess.maximal_power`](../../LevyIntegration/Estimates/Combination.lean#L85)
- **Definitions and types** · [`Noise.gaussianConstant`](../../LevyIntegration/Estimates/Combination.lean#L78)

## [Estimates.Comparison](../../LevyIntegration/Estimates/Comparison.lean)

Maximal moments from stopped values and a space-time clock.

- **Results** · [`Noise.StoppedMoment.finite_tail`](../../LevyIntegration/Estimates/Comparison.lean#L35) · [`Noise.StoppedMoment.maximal`](../../LevyIntegration/Estimates/Comparison.lean#L61)
- **Definitions and types** · [`Noise.StoppedMoment`](../../LevyIntegration/Estimates/Comparison.lean#L25)

## [Estimates.Crossing](../../LevyIntegration/Estimates/Crossing.lean)

Threshold crossings on arbitrary finite observation sets.

- **Results** · [`MaximalInequality.first_hit_finite`](../../LevyIntegration/Estimates/Crossing.lean#L18) · [`MaximalInequality.peak_stop`](../../LevyIntegration/Estimates/Crossing.lean#L57)

## [Estimates.Cutoff](../../LevyIntegration/Estimates/Cutoff.lean)

Orthogonality of the Gaussian process to retained marked integrals.

- **Results** · [`Noise.RealPredictable.markCutoff_gridBV`](../../LevyIntegration/Estimates/Cutoff.lean#L22) · [`Noise.GaussianWhite.IsProcess.expected_bracket`](../../LevyIntegration/Estimates/Cutoff.lean#L40) · [`Noise.GaussianWhite.IsProcess.orthogonal_cutoff`](../../LevyIntegration/Estimates/Cutoff.lean#L50)

## [Estimates.Doob](../../LevyIntegration/Estimates/Doob.lean)

Doob's Lᵖ maximal inequality for a finite set of times.

- **Results** · [`MaximalInequality.finite_doob`](../../LevyIntegration/Estimates/Doob.lean#L76) · [`MaximalInequality.finite_doob_enn`](../../LevyIntegration/Estimates/Doob.lean#L100)
- **Private proofs** · [`MaximalInequality.weighted_le`](../../LevyIntegration/Estimates/Doob.lean#L20) · [`MaximalInequality.finite_bound`](../../LevyIntegration/Estimates/Doob.lean#L32)

## [Estimates.Drift](../../LevyIntegration/Estimates/Drift.lean)

Drift normalization for an arbitrary homogeneous jump noise.

- **Results** · [`Noise.MomentAssumptions.hasMoment`](../../LevyIntegration/Estimates/Drift.lean#L28) · [`Noise.HasMoment.normalized`](../../LevyIntegration/Estimates/Drift.lean#L36) · [`Noise.Predictable.normalized`](../../LevyIntegration/Estimates/Drift.lean#L39) · [`Noise.drift_sub_normalized`](../../LevyIntegration/Estimates/Drift.lean#L48) · [`Noise.HasMoment.normalized_admissible`](../../LevyIntegration/Estimates/Drift.lean#L53) · [`Noise.HasMoment.admissible_iff`](../../LevyIntegration/Estimates/Drift.lean#L61)
- **Definitions and types** · [`Noise.HasMoment`](../../LevyIntegration/Estimates/Drift.lean#L23) · [`Noise.normalizedNoise`](../../LevyIntegration/Estimates/Drift.lean#L33) · [`Noise.residualRate`](../../LevyIntegration/Estimates/Drift.lean#L43) · [`Noise.residualMass`](../../LevyIntegration/Estimates/Drift.lean#L45)

## [Estimates.Energy](../../LevyIntegration/Estimates/Energy.lean)

Maximal moments controlled by the energy clock.

- **Results** · [`Noise.GaussianWhite.Integral.energy_eq`](../../LevyIntegration/Estimates/Energy.lean#L25) · [`Noise.MixedBasis.IsIntegral.energy_eq`](../../LevyIntegration/Estimates/Energy.lean#L36) · [`Noise.energy_stopped`](../../LevyIntegration/Estimates/Energy.lean#L50) · [`Noise.energy_stopped_finite`](../../LevyIntegration/Estimates/Energy.lean#L55) · [`Noise.GaussianWhite.IsProcess.stoppedMoment`](../../LevyIntegration/Estimates/Energy.lean#L65) · [`Noise.MixedBasis.IsProcess.stoppedMoment`](../../LevyIntegration/Estimates/Energy.lean#L76) · [`Noise.IsIntegralProcess.stoppedMoment`](../../LevyIntegration/Estimates/Energy.lean#L85)

## [Estimates.GeneralPower](../../LevyIntegration/Estimates/GeneralPower.lean)

Maximal moments including the uncompensated drift.

- **Results** · [`Noise.HasMoment.maximal_power`](../../LevyIntegration/Estimates/GeneralPower.lean#L23) · [`Noise.GaussianWhite.pair_maximal_with_drift`](../../LevyIntegration/Estimates/GeneralPower.lean#L59) · [`Noise.MixedBasis.maximal_with_drift`](../../LevyIntegration/Estimates/GeneralPower.lean#L81)

## [Estimates.Isometry](../../LevyIntegration/Estimates/Isometry.lean)

The exact isometry for centered finite-variance mixed Lévy noise.

- **Results** · [`Noise.MixedBasis.varianceRate_nonneg`](../../LevyIntegration/Estimates/Isometry.lean#L30) · [`Noise.MixedBasis.exists_L2`](../../LevyIntegration/Estimates/Isometry.lean#L33) · [`Noise.MixedBasis.IsIntegral.split_L2`](../../LevyIntegration/Estimates/Isometry.lean#L39) · [`Noise.MixedBasis.IsIntegral.memLp`](../../LevyIntegration/Estimates/Isometry.lean#L48) · [`Noise.MixedBasis.IsIntegral.mean_zero`](../../LevyIntegration/Estimates/Isometry.lean#L54) · [`Noise.MixedBasis.IsIntegral.covariance`](../../LevyIntegration/Estimates/Isometry.lean#L64) · [`Noise.MixedBasis.IsIntegral.second_moment`](../../LevyIntegration/Estimates/Isometry.lean#L93)
- **Definitions and types** · [`Noise.MixedBasis.varianceRate`](../../LevyIntegration/Estimates/Isometry.lean#L28)

## [Estimates.Layer](../../LevyIntegration/Estimates/Layer.lean)

Fractional moments of a capped tail bound.

- **Results** · [`MaximalInequality.cap_integral`](../../LevyIntegration/Estimates/Layer.lean#L42) · [`MaximalInequality.fractional_bound`](../../LevyIntegration/Estimates/Layer.lean#L83)
- **Private proofs** · [`MaximalInequality.power_mass`](../../LevyIntegration/Estimates/Layer.lean#L18) · [`MaximalInequality.volume_le`](../../LevyIntegration/Estimates/Layer.lean#L32)

## [Estimates.Limit](../../LevyIntegration/Estimates/Limit.lean)

Orthogonality is closed in L².

- **Results** · [`Noise.finite_to_mark_memLp`](../../LevyIntegration/Estimates/Limit.lean#L20) · [`Noise.CompensatedL2.isometry`](../../LevyIntegration/Estimates/Limit.lean#L29) · [`Noise.cut_limit`](../../LevyIntegration/Estimates/Limit.lean#L40) · [`Noise.orthogonal_limit`](../../LevyIntegration/Estimates/Limit.lean#L70)
- **Private proofs** · [`Noise.limit_L2`](../../LevyIntegration/Estimates/Limit.lean#L62)

## [Estimates.Localization](../../LevyIntegration/Estimates/Localization.lean)

Mixed local martingales with almost surely finite energy.

- **Results** · [`Noise.MixedBasis.admissible_of_energy`](../../LevyIntegration/Estimates/Localization.lean#L28) · [`Noise.MixedBasis.locally_of_energy`](../../LevyIntegration/Estimates/Localization.lean#L40) · [`Noise.MixedBasis.predictableBracket_predictable`](../../LevyIntegration/Estimates/Localization.lean#L44) · [`Noise.MixedBasis.predictableBracket_stopped`](../../LevyIntegration/Estimates/Localization.lean#L49) · [`Noise.MixedBasis.IsProcess.indicator_stopped`](../../LevyIntegration/Estimates/Localization.lean#L57) · [`Noise.MixedBasis.IsProcess.locally_square_martingale`](../../LevyIntegration/Estimates/Localization.lean#L73) · [`Noise.MixedBasis.IsProcess.product_local_martingale`](../../LevyIntegration/Estimates/Localization.lean#L84) · [`Noise.MixedBasis.local_martingale_of_energy`](../../LevyIntegration/Estimates/Localization.lean#L113)

## [Estimates.Marked](../../LevyIntegration/Estimates/Marked.lean)

Orthogonality of the Gaussian and compensated Poisson integrals.

- **Results** · [`Noise.CompensatedL2.cutoff_L2`](../../LevyIntegration/Estimates/Marked.lean#L23) · [`Noise.locallySquare_of_energy`](../../LevyIntegration/Estimates/Marked.lean#L52) · [`Noise.GaussianWhite.Integral.time_L2`](../../LevyIntegration/Estimates/Marked.lean#L60) · [`Noise.GaussianWhite.Integral.orthogonal`](../../LevyIntegration/Estimates/Marked.lean#L77)

## [Estimates.Martingale](../../LevyIntegration/Estimates/Martingale.lean)

Predictable covariance and mixed martingales.

- **Results** · [`Noise.MixedBasis.IsProcess.masked_increment`](../../LevyIntegration/Estimates/Martingale.lean#L27) · [`Noise.MixedBasis.IsProcess.memLp`](../../LevyIntegration/Estimates/Martingale.lean#L41) · [`Noise.MixedBasis.IsProcess.martingale`](../../LevyIntegration/Estimates/Martingale.lean#L44) · [`Noise.MixedBasis.IsProcess.setIntegral_product`](../../LevyIntegration/Estimates/Martingale.lean#L70) · [`Noise.MixedBasis.IsProcess.product_martingale`](../../LevyIntegration/Estimates/Martingale.lean#L111) · [`Noise.MixedBasis.IsProcess.square_martingale`](../../LevyIntegration/Estimates/Martingale.lean#L135)
- **Definitions and types** · [`Noise.MixedBasis.predictableBracket`](../../LevyIntegration/Estimates/Martingale.lean#L58)
- **Private proofs** · [`Noise.MixedBasis.masked_energy`](../../LevyIntegration/Estimates/Martingale.lean#L61)

## [Estimates.Maximal](../../LevyIntegration/Estimates/Maximal.lean)

Explicit L² and fractional estimates for the running supremum.

- **Results** · [`Noise.doob_two`](../../LevyIntegration/Estimates/Maximal.lean#L23) · [`Noise.GaussianWhite.IsProcess.maximal_L2`](../../LevyIntegration/Estimates/Maximal.lean#L31) · [`Noise.MixedBasis.IsProcess.maximal_L2`](../../LevyIntegration/Estimates/Maximal.lean#L38) · [`Noise.IsIntegralProcess.maximal_L2`](../../LevyIntegration/Estimates/Maximal.lean#L46) · [`Noise.GaussianWhite.IsProcess.maximal_fractional`](../../LevyIntegration/Estimates/Maximal.lean#L54) · [`Noise.MixedBasis.IsProcess.maximal_fractional`](../../LevyIntegration/Estimates/Maximal.lean#L60) · [`Noise.IsIntegralProcess.maximal_fractional`](../../LevyIntegration/Estimates/Maximal.lean#L67)

## [Estimates.MixedPower](../../LevyIntegration/Estimates/MixedPower.lean)

Maximal power estimates for the mixed basis.

- **Results** · [`Noise.GaussianWhite.pair_maximal_power`](../../LevyIntegration/Estimates/MixedPower.lean#L24) · [`Noise.MixedBasis.maximal_power`](../../LevyIntegration/Estimates/MixedPower.lean#L45)

## [Estimates.Operator](../../LevyIntegration/Estimates/Operator.lean)

The continuous linear mixed Itô integral.

- **Results** · [`Noise.MixedBasis.integralL2_eq`](../../LevyIntegration/Estimates/Operator.lean#L30) · [`Noise.MixedBasis.integralL2_inner`](../../LevyIntegration/Estimates/Operator.lean#L39) · [`Noise.MixedBasis.norm_integralL2`](../../LevyIntegration/Estimates/Operator.lean#L51)
- **Definitions and types** · [`Noise.MixedBasis.integralL2`](../../LevyIntegration/Estimates/Operator.lean#L27)

## [Estimates.Orthogonal](../../LevyIntegration/Estimates/Orthogonal.lean)

Orthogonality from a continuous bracket and vanishing cross sums.

- **Results** · [`Noise.orthogonal_gridBV`](../../LevyIntegration/Estimates/Orthogonal.lean#L96)
- **Private proofs** · [`Noise.lower_moment`](../../LevyIntegration/Estimates/Orthogonal.lean#L27) · [`Noise.square_minimum`](../../LevyIntegration/Estimates/Orthogonal.lean#L70)

## [Estimates.Peak](../../LevyIntegration/Estimates/Peak.lean)

Finite maxima and the deterministic inequalities for Doob's estimate.

- **Results** · [`MaximalInequality.young`](../../LevyIntegration/Estimates/Peak.lean#L19) · [`MaximalInequality.peak_step`](../../LevyIntegration/Estimates/Peak.lean#L30) · [`MaximalInequality.peak_nonneg`](../../LevyIntegration/Estimates/Peak.lean#L47) · [`MaximalInequality.peak_empty`](../../LevyIntegration/Estimates/Peak.lean#L51) · [`MaximalInequality.peak_insert`](../../LevyIntegration/Estimates/Peak.lean#L56) · [`MaximalInequality.peak_measurable`](../../LevyIntegration/Estimates/Peak.lean#L60) · [`MaximalInequality.peak_memLp`](../../LevyIntegration/Estimates/Peak.lean#L70) · [`MaximalInequality.abs_moment`](../../LevyIntegration/Estimates/Peak.lean#L79) · [`MaximalInequality.peak_moment`](../../LevyIntegration/Estimates/Peak.lean#L84) · [`MaximalInequality.weighted_moment`](../../LevyIntegration/Estimates/Peak.lean#L88)
- **Definitions and types** · [`MaximalInequality.peak`](../../LevyIntegration/Estimates/Peak.lean#L43)

## [Estimates.Power](../../LevyIntegration/Estimates/Power.lean)

Power moments and the choice of compensation for jump noise.

- **Results** · [`Noise.MomentAssumptions.of_centered`](../../LevyIntegration/Estimates/Power.lean#L30) · [`Noise.MomentAssumptions.of_uncompensated`](../../LevyIntegration/Estimates/Power.lean#L44) · [`Noise.White.momentAssumptions`](../../LevyIntegration/Estimates/Power.lean#L49) · [`Noise.mark_power`](../../LevyIntegration/Estimates/Power.lean#L52) · [`Noise.MomentAssumptions.adjust_integrable`](../../LevyIntegration/Estimates/Power.lean#L58) · [`Noise.MomentAssumptions.drift_eq`](../../LevyIntegration/Estimates/Power.lean#L66) · [`Noise.MomentAssumptions.localDrift_zero`](../../LevyIntegration/Estimates/Power.lean#L80) · [`Noise.MomentAssumptions.characteristic_le`](../../LevyIntegration/Estimates/Power.lean#L84) · [`Noise.jump_power_path`](../../LevyIntegration/Estimates/Power.lean#L105) · [`Noise.jump_power`](../../LevyIntegration/Estimates/Power.lean#L114) · [`Noise.MomentAssumptions.admissible`](../../LevyIntegration/Estimates/Power.lean#L121) · [`Noise.MomentAssumptions.estimate`](../../LevyIntegration/Estimates/Power.lean#L133)
- **Definitions and types** · [`Noise.momentRate`](../../LevyIntegration/Estimates/Power.lean#L20) · [`Noise.MomentAssumptions`](../../LevyIntegration/Estimates/Power.lean#L24) · [`Noise.powerDensity`](../../LevyIntegration/Estimates/Power.lean#L96) · [`Noise.pathPower`](../../LevyIntegration/Estimates/Power.lean#L99) · [`Noise.fieldPower`](../../LevyIntegration/Estimates/Power.lean#L102)

## [Estimates.PowerClock](../../LevyIntegration/Estimates/PowerClock.lean)

Power clocks and localization without a second moment.

- **Results** · [`Noise.past_power`](../../LevyIntegration/Estimates/PowerClock.lean#L24) · [`Noise.Predictable.power_clock`](../../LevyIntegration/Estimates/PowerClock.lean#L40) · [`Noise.power_stopped`](../../LevyIntegration/Estimates/PowerClock.lean#L48) · [`Noise.MomentAssumptions.locally`](../../LevyIntegration/Estimates/PowerClock.lean#L53) · [`Noise.MomentAssumptions.stoppedMoment`](../../LevyIntegration/Estimates/PowerClock.lean#L57) · [`Noise.MomentAssumptions.maximal_fractional`](../../LevyIntegration/Estimates/PowerClock.lean#L71)

## [Estimates.PowerMartingale](../../LevyIntegration/Estimates/PowerMartingale.lean)

Martingales under a finite power moment.

- **Results** · [`Noise.abs_upTo_le`](../../LevyIntegration/Estimates/PowerMartingale.lean#L23) · [`Noise.fieldPower_mono`](../../LevyIntegration/Estimates/PowerMartingale.lean#L29) · [`Noise.MomentAssumptions.martingale`](../../LevyIntegration/Estimates/PowerMartingale.lean#L38) · [`Noise.upTo_min`](../../LevyIntegration/Estimates/PowerMartingale.lean#L73) · [`Noise.rightContinuous_min_ae`](../../LevyIntegration/Estimates/PowerMartingale.lean#L79) · [`Noise.runningSup_min`](../../LevyIntegration/Estimates/PowerMartingale.lean#L87) · [`Noise.IsIntegralProcess.truncate_time`](../../LevyIntegration/Estimates/PowerMartingale.lean#L93) · [`Noise.MomentAssumptions.doob`](../../LevyIntegration/Estimates/PowerMartingale.lean#L99)

## [Estimates.PowerMean](../../LevyIntegration/Estimates/PowerMean.lean)

Zero expectation without finite variance.

- **Results** · [`Noise.MomentAssumptions.limit`](../../LevyIntegration/Estimates/PowerMean.lean#L20) · [`Noise.MomentAssumptions.memLp`](../../LevyIntegration/Estimates/PowerMean.lean#L33) · [`Noise.MomentAssumptions.mean_zero`](../../LevyIntegration/Estimates/PowerMean.lean#L44)

## [Estimates.Product](../../LevyIntegration/Estimates/Product.lean)

Strong orthogonality of Gaussian and jump martingales.

- **Results** · [`Noise.GaussianWhite.IsProcess.orthogonal_martingale`](../../LevyIntegration/Estimates/Product.lean#L26) · [`Noise.GaussianWhite.IsProcess.orthogonal_marked`](../../LevyIntegration/Estimates/Product.lean#L58) · [`Noise.GaussianWhite.IsProcess.orthogonal_white`](../../LevyIntegration/Estimates/Product.lean#L66)

## [Estimates.Scaled](../../LevyIntegration/Estimates/Scaled.lean)

Maximal estimates in terms of the actual jump intensity.

- **Results** · [`Noise.jumpPower_eq`](../../LevyIntegration/Estimates/Scaled.lean#L26) · [`Noise.MomentAssumptions.past_eq`](../../LevyIntegration/Estimates/Scaled.lean#L33) · [`Noise.MomentAssumptions.maximal_power`](../../LevyIntegration/Estimates/Scaled.lean#L40)
- **Definitions and types** · [`Noise.jumpPower`](../../LevyIntegration/Estimates/Scaled.lean#L23) · [`Noise.jumpPowerDensity`](../../LevyIntegration/Estimates/Scaled.lean#L30)

## [Estimates.Shift](../../LevyIntegration/Estimates/Shift.lean)

Removing the ordinary drift integral from the stochastic process.

- **Results** · [`Noise.IsIntegralProcess.normalized`](../../LevyIntegration/Estimates/Shift.lean#L24) · [`Noise.residualProcess_ae`](../../LevyIntegration/Estimates/Shift.lean#L40) · [`Noise.residualProcess_continuous`](../../LevyIntegration/Estimates/Shift.lean#L49) · [`Noise.residualProcess_maximal`](../../LevyIntegration/Estimates/Shift.lean#L55)
- **Definitions and types** · [`Noise.residualProcess`](../../LevyIntegration/Estimates/Shift.lean#L21)

## [Estimates.SmallMaximal](../../LevyIntegration/Estimates/SmallMaximal.lean)

Maximal estimates at and below the first moment.

- **Results** · [`Noise.runningSup_rpow_le_ae`](../../LevyIntegration/Estimates/SmallMaximal.lean#L21) · [`Noise.MomentAssumptions.small_bound`](../../LevyIntegration/Estimates/SmallMaximal.lean#L49) · [`Noise.MomentAssumptions.maximal_small`](../../LevyIntegration/Estimates/SmallMaximal.lean#L73) · [`Noise.MomentAssumptions.maximal`](../../LevyIntegration/Estimates/SmallMaximal.lean#L93)
- **Private proofs** · [`Noise.jump_power_mono`](../../LevyIntegration/Estimates/SmallMaximal.lean#L41)

## [Estimates.Supremum](../../LevyIntegration/Estimates/Supremum.lean)

Maximal inequality on the entire closed time interval.

- **Results** · [`MaximalInequality.le_runningSup`](../../LevyIntegration/Estimates/Supremum.lean#L27) · [`MaximalInequality.sampleTimes_le`](../../LevyIntegration/Estimates/Supremum.lean#L33) · [`MaximalInequality.peak_le_runningSup`](../../LevyIntegration/Estimates/Supremum.lean#L40) · [`MaximalInequality.le_peak`](../../LevyIntegration/Estimates/Supremum.lean#L48) · [`MaximalInequality.runningSup_eq`](../../LevyIntegration/Estimates/Supremum.lean#L55) · [`MaximalInequality.runningSup_aemeasurable`](../../LevyIntegration/Estimates/Supremum.lean#L74) · [`MaximalInequality.runningSup_moment`](../../LevyIntegration/Estimates/Supremum.lean#L81) · [`MaximalInequality.doob`](../../LevyIntegration/Estimates/Supremum.lean#L100)
- **Definitions and types** · [`MaximalInequality.runningSup`](../../LevyIntegration/Estimates/Supremum.lean#L23) · [`MaximalInequality.sampleTimes`](../../LevyIntegration/Estimates/Supremum.lean#L30)

## [Estimates](../../LevyIntegration/Estimates.lean)

Orthogonality, mixed isometry and moment bounds.


## [Mixed.Associativity](../../LevyIntegration/Mixed/Associativity.lean)

Associativity of mixed Lévy integration.

- **Results** · [`Noise.MixedBasis.weighted_sameTests`](../../LevyIntegration/Mixed/Associativity.lean#L38) · [`Noise.MixedBasis.weighted_mean`](../../LevyIntegration/Mixed/Associativity.lean#L45) · [`Noise.MixedBasis.weighted_outerMean`](../../LevyIntegration/Mixed/Associativity.lean#L49) · [`Noise.MixedBasis.weighted_integrable_iff`](../../LevyIntegration/Mixed/Associativity.lean#L54) · [`Noise.MixedBasis.associativity`](../../LevyIntegration/Mixed/Associativity.lean#L62) · [`Noise.MixedBasis.process_associativity`](../../LevyIntegration/Mixed/Associativity.lean#L69)
- **Definitions and types** · [`Noise.MixedBasis.weightedRule`](../../LevyIntegration/Mixed/Associativity.lean#L30)

## [Mixed.Convergence](../../LevyIntegration/Mixed/Convergence.lean)

Convergence in the mixed Daniell mean and countable additivity.

- **Results** · [`Noise.MixedBasis.Admissible.mono`](../../LevyIntegration/Mixed/Convergence.lean#L21) · [`Noise.MixedBasis.of_simple`](../../LevyIntegration/Mixed/Convergence.lean#L30) · [`Noise.MixedBasis.IsIntegral.tendsto_of_dominated`](../../LevyIntegration/Mixed/Convergence.lean#L34) · [`Noise.MixedBasis.IsIntegral.mean_bound`](../../LevyIntegration/Mixed/Convergence.lean#L52) · [`Noise.MixedBasis.IsIntegral.tendsto_of_mean`](../../LevyIntegration/Mixed/Convergence.lean#L74) · [`Noise.MixedBasis.dominated_mean`](../../LevyIntegration/Mixed/Convergence.lean#L85) · [`Noise.MixedBasis.IsIntegral.countably_additive`](../../LevyIntegration/Mixed/Convergence.lean#L104)

## [Mixed.Coupling](../../LevyIntegration/Mixed/Coupling.lean)

The coupling extends from sets to deterministic integrals.

- **Results** · [`Noise.MixedBasis.independent_deterministic`](../../LevyIntegration/Mixed/Coupling.lean#L134)
- **Private proofs** · [`Noise.MixedBasis.simple_tests`](../../LevyIntegration/Mixed/Coupling.lean#L27) · [`Noise.MixedBasis.expand_test`](../../LevyIntegration/Mixed/Coupling.lean#L45) · [`Noise.MixedBasis.independent_simple`](../../LevyIntegration/Mixed/Coupling.lean#L71) · [`Noise.MixedBasis.independent_limit`](../../LevyIntegration/Mixed/Coupling.lean#L109)

## [Mixed.Integral](../../LevyIntegration/Mixed/Integral.lean)

The full mixed integral.

- **Results** · [`Noise.MixedBasis.admissible_iff`](../../LevyIntegration/Mixed/Integral.lean#L34) · [`Noise.MixedBasis.IsIntegral.admissible`](../../LevyIntegration/Mixed/Integral.lean#L44) · [`Noise.MixedBasis.exists_integral`](../../LevyIntegration/Mixed/Integral.lean#L47) · [`Noise.MixedBasis.IsIntegral.unique`](../../LevyIntegration/Mixed/Integral.lean#L52) · [`Noise.MixedBasis.IsIntegral.congr`](../../LevyIntegration/Mixed/Integral.lean#L55) · [`Noise.MixedBasis.of_components`](../../LevyIntegration/Mixed/Integral.lean#L59) · [`Noise.MixedBasis.IsIntegral.components`](../../LevyIntegration/Mixed/Integral.lean#L76) · [`Noise.MixedBasis.IsIntegral.aemeasurable`](../../LevyIntegration/Mixed/Integral.lean#L85) · [`Noise.MixedBasis.IsIntegral.congr_ae`](../../LevyIntegration/Mixed/Integral.lean#L89) · [`Noise.MixedBasis.integral_zero`](../../LevyIntegration/Mixed/Integral.lean#L102) · [`Noise.MixedBasis.IsIntegral.add`](../../LevyIntegration/Mixed/Integral.lean#L108) · [`Noise.MixedBasis.IsIntegral.sub`](../../LevyIntegration/Mixed/Integral.lean#L117) · [`Noise.MixedBasis.IsIntegral.smul`](../../LevyIntegration/Mixed/Integral.lean#L127) · [`Noise.MixedBasis.IsIntegral.finset_sum`](../../LevyIntegration/Mixed/Integral.lean#L134)
- **Definitions and types** · [`Noise.MixedBasis.Admissible`](../../LevyIntegration/Mixed/Integral.lean#L25) · [`Noise.MixedBasis.IsIntegral`](../../LevyIntegration/Mixed/Integral.lean#L30)

## [Mixed.Law](../../LevyIntegration/Mixed/Law.lean)

The mixed Lévy–Khintchine formula on the full deterministic domain.

- **Results** · [`Noise.MixedBasis.deterministic_components`](../../LevyIntegration/Mixed/Law.lean#L22) · [`Noise.MixedBasis.IsIntegral.charFun`](../../LevyIntegration/Mixed/Law.lean#L46) · [`Noise.MixedBasis.IsIntegral.weighted_sum`](../../LevyIntegration/Mixed/Law.lean#L66) · [`Noise.MixedBasis.IsIntegral.charFun_pi`](../../LevyIntegration/Mixed/Law.lean#L79)
- **Definitions and types** · [`Noise.MixedBasis.logCharacteristic`](../../LevyIntegration/Mixed/Law.lean#L41)

## [Mixed.Maximal](../../LevyIntegration/Mixed/Maximal.lean)

Uniform approximation for the mixed integral process.

- **Results** · [`Noise.MixedBasis.IsProcess.zero`](../../LevyIntegration/Mixed/Maximal.lean#L20) · [`Noise.MixedBasis.IsProcess.sub`](../../LevyIntegration/Mixed/Maximal.lean#L29) · [`Noise.MixedBasis.IsProcess.add`](../../LevyIntegration/Mixed/Maximal.lean#L38) · [`Noise.MixedBasis.IsProcess.smul`](../../LevyIntegration/Mixed/Maximal.lean#L47) · [`Noise.MixedBasis.IsProcess.maximal`](../../LevyIntegration/Mixed/Maximal.lean#L57) · [`Noise.MixedBasis.IsProcess.ucp`](../../LevyIntegration/Mixed/Maximal.lean#L65) · [`Noise.MixedBasis.IsProcess.ucp_of_dominated`](../../LevyIntegration/Mixed/Maximal.lean#L87)

## [Mixed.Mean](../../LevyIntegration/Mixed/Mean.lean)

Triangle inequality and closure for the mixed Daniell mean.

- **Results** · [`Noise.MixedBasis.Admissible.smul`](../../LevyIntegration/Mixed/Mean.lean#L19) · [`Noise.MixedBasis.Admissible.mul_bounded`](../../LevyIntegration/Mixed/Mean.lean#L24) · [`Noise.MixedBasis.Admissible.mul_simple`](../../LevyIntegration/Mixed/Mean.lean#L30) · [`Noise.MixedBasis.mean_add_le`](../../LevyIntegration/Mixed/Mean.lean#L36) · [`Noise.MixedBasis.admissible_of_mean_limit`](../../LevyIntegration/Mixed/Mean.lean#L41)

## [Mixed.Process](../../LevyIntegration/Mixed/Process.lean)

The càdlàg integral against the full Lévy basis.

- **Results** · [`Noise.MixedBasis.upTo_smul`](../../LevyIntegration/Mixed/Process.lean#L30) · [`Noise.MixedBasis.stopAt_smul`](../../LevyIntegration/Mixed/Process.lean#L37) · [`Noise.MixedBasis.locally_iff`](../../LevyIntegration/Mixed/Process.lean#L43) · [`Noise.MixedBasis.IsProcess.locally`](../../LevyIntegration/Mixed/Process.lean#L48) · [`Noise.MixedBasis.IsProcess.congr`](../../LevyIntegration/Mixed/Process.lean#L51) · [`Noise.MixedBasis.IsProcess.unique`](../../LevyIntegration/Mixed/Process.lean#L55) · [`Noise.MixedBasis.IsProcess.indistinguishable`](../../LevyIntegration/Mixed/Process.lean#L59) · [`Noise.MixedBasis.process_add`](../../LevyIntegration/Mixed/Process.lean#L65) · [`Noise.MixedBasis.IsProcess.components`](../../LevyIntegration/Mixed/Process.lean#L73) · [`Noise.MixedBasis.IsProcess.adapted`](../../LevyIntegration/Mixed/Process.lean#L84) · [`Noise.MixedBasis.IsProcess.stopped`](../../LevyIntegration/Mixed/Process.lean#L88) · [`Noise.MixedBasis.IsProcess.stopped_indistinguishable`](../../LevyIntegration/Mixed/Process.lean#L97) · [`Noise.MixedBasis.IsProcess.stoppedValue`](../../LevyIntegration/Mixed/Process.lean#L105) · [`Noise.MixedBasis.exists_decomposition`](../../LevyIntegration/Mixed/Process.lean#L117) · [`Noise.MixedBasis.exists_cadlag_stopped`](../../LevyIntegration/Mixed/Process.lean#L129) · [`Noise.MixedBasis.process_criterion`](../../LevyIntegration/Mixed/Process.lean#L139)
- **Definitions and types** · [`Noise.MixedBasis.LocallyAdmissible`](../../LevyIntegration/Mixed/Process.lean#L22) · [`Noise.MixedBasis.IsProcess`](../../LevyIntegration/Mixed/Process.lean#L25)

## [Mixed.Scattering](../../LevyIntegration/Mixed/Scattering.lean)

Independent scattering for deterministic integrands.

- **Results** · [`Noise.MixedBasis.IsIntegral.phase_sum_of_disjoint`](../../LevyIntegration/Mixed/Scattering.lean#L39) · [`Noise.MixedBasis.IsIntegral.iIndepFun`](../../LevyIntegration/Mixed/Scattering.lean#L91)
- **Private proofs** · [`Noise.MixedBasis.phase_product`](../../LevyIntegration/Mixed/Scattering.lean#L22) · [`Noise.MixedBasis.independent_finite`](../../LevyIntegration/Mixed/Scattering.lean#L64)

## [Mixed](../../LevyIntegration/Mixed.lean)

Lévy integration with Gaussian, jump and drift terms.


## [Pair.Bracket](../../LevyIntegration/Pair/Bracket.lean)

Actual jumps and quadratic variation with separate integrands.

- **Results** · [`Noise.GaussianWhite.PairProcess.add`](../../LevyIntegration/Pair/Bracket.lean#L23) · [`Noise.GaussianWhite.PairProcess.jumps`](../../LevyIntegration/Pair/Bracket.lean#L33) · [`Noise.GaussianWhite.PairProcess.gridVariation`](../../LevyIntegration/Pair/Bracket.lean#L46) · [`Noise.GaussianWhite.pair_jumps`](../../LevyIntegration/Pair/Bracket.lean#L59) · [`Noise.GaussianWhite.pair_polarization`](../../LevyIntegration/Pair/Bracket.lean#L75)
- **Definitions and types** · [`Noise.GaussianWhite.pairVariation`](../../LevyIntegration/Pair/Bracket.lean#L43)

## [Pair.Covariance](../../LevyIntegration/Pair/Covariance.lean)

Covariance for different Gaussian and jump integrands.

- **Results** · [`Noise.GaussianWhite.PairIntegral.split_L2`](../../LevyIntegration/Pair/Covariance.lean#L23) · [`Noise.GaussianWhite.PairIntegral.memLp`](../../LevyIntegration/Pair/Covariance.lean#L28) · [`Noise.GaussianWhite.PairIntegral.mean_zero`](../../LevyIntegration/Pair/Covariance.lean#L33) · [`Noise.GaussianWhite.PairIntegral.covariance`](../../LevyIntegration/Pair/Covariance.lean#L40) · [`Noise.GaussianWhite.PairProcess.martingale`](../../LevyIntegration/Pair/Covariance.lean#L66)

## [Pair.Fubini](../../LevyIntegration/Pair/Fubini.lean)

Stochastic Fubini with different jump and Gaussian integrands.

- **Results** · [`Noise.GaussianWhite.pair_fubini_of_components`](../../LevyIntegration/Pair/Fubini.lean#L31) · [`Noise.GaussianWhite.pair_fubini`](../../LevyIntegration/Pair/Fubini.lean#L41) · [`Noise.GaussianWhite.pair_fubini_of_envelopes`](../../LevyIntegration/Pair/Fubini.lean#L52)
- **Definitions and types** · [`Noise.GaussianWhite.PairFubini`](../../LevyIntegration/Pair/Fubini.lean#L25)

## [Pair.Gradient](../../LevyIntegration/Pair/Gradient.lean)

Gradient integrals with a common predictable weight.

- **Results** · [`Noise.GaussianWhite.pair_finset_sum`](../../LevyIntegration/Pair/Gradient.lean#L26) · [`Noise.GaussianWhite.PairProcess.firstOrder`](../../LevyIntegration/Pair/Gradient.lean#L38) · [`Noise.GaussianWhite.pair_gradient`](../../LevyIntegration/Pair/Gradient.lean#L56)

## [Pair.Integral](../../LevyIntegration/Pair/Integral.lean)

Distinct integrands for the jump and Gaussian parts.

- **Results** · [`Noise.GaussianWhite.pair_zero`](../../LevyIntegration/Pair/Integral.lean#L32) · [`Noise.GaussianWhite.PairIntegral.predictable`](../../LevyIntegration/Pair/Integral.lean#L35) · [`Noise.GaussianWhite.PairIntegral.finite`](../../LevyIntegration/Pair/Integral.lean#L40) · [`Noise.GaussianWhite.pair_daniell_iff`](../../LevyIntegration/Pair/Integral.lean#L45) · [`Noise.GaussianWhite.pair_criterion`](../../LevyIntegration/Pair/Integral.lean#L49) · [`Noise.GaussianWhite.PairIntegral.unique`](../../LevyIntegration/Pair/Integral.lean#L57) · [`Noise.GaussianWhite.PairIntegral.aemeasurable`](../../LevyIntegration/Pair/Integral.lean#L63) · [`Noise.GaussianWhite.PairIntegral.congr`](../../LevyIntegration/Pair/Integral.lean#L67) · [`Noise.GaussianWhite.PairIntegral.add`](../../LevyIntegration/Pair/Integral.lean#L73) · [`Noise.GaussianWhite.PairIntegral.sub`](../../LevyIntegration/Pair/Integral.lean#L79) · [`Noise.GaussianWhite.PairIntegral.smul`](../../LevyIntegration/Pair/Integral.lean#L86) · [`Noise.MixedBasis.pair_iff`](../../LevyIntegration/Pair/Integral.lean#L93)
- **Definitions and types** · [`Noise.GaussianWhite.PairIntegral`](../../LevyIntegration/Pair/Integral.lean#L29)

## [Pair.Ito](../../LevyIntegration/Pair/Ito.lean)

Itô formula for jump and Gaussian fields with different spatial profiles.

- **Results** · [`Noise.GaussianWhite.pair_gradient_finite`](../../LevyIntegration/Pair/Ito.lean#L27) · [`Noise.GaussianWhite.pair_ito_process`](../../LevyIntegration/Pair/Ito.lean#L44) · [`Noise.GaussianWhite.exists_pair_ito`](../../LevyIntegration/Pair/Ito.lean#L62) · [`Noise.GaussianWhite.pair_ito_of_fields`](../../LevyIntegration/Pair/Ito.lean#L78)

## [Pair.Matrix](../../LevyIntegration/Pair/Matrix.lean)

Matrix covariation for paired processes.

- **Results** · [`Noise.GaussianWhite.pair_jumpCross_interval`](../../LevyIntegration/Pair/Matrix.lean#L26) · [`Noise.GaussianWhite.pair_polarizedClock`](../../LevyIntegration/Pair/Matrix.lean#L43) · [`Noise.GaussianWhite.pair_rawCovariation`](../../LevyIntegration/Pair/Matrix.lean#L55)

## [Pair.Process](../../LevyIntegration/Pair/Process.lean)

Paired integrals on bounded time intervals.

- **Results** · [`Noise.GaussianWhite.PairProcess.finite`](../../LevyIntegration/Pair/Process.lean#L27) · [`Noise.GaussianWhite.PairProcess.of_sum`](../../LevyIntegration/Pair/Process.lean#L31) · [`Noise.GaussianWhite.PairProcess.initial`](../../LevyIntegration/Pair/Process.lean#L35) · [`Noise.GaussianWhite.PairProcess.unique`](../../LevyIntegration/Pair/Process.lean#L40) · [`Noise.GaussianWhite.PairProcess.congr`](../../LevyIntegration/Pair/Process.lean#L43) · [`Noise.GaussianWhite.PairProcess.indistinguishable`](../../LevyIntegration/Pair/Process.lean#L46) · [`Noise.GaussianWhite.PairProcess.components`](../../LevyIntegration/Pair/Process.lean#L52) · [`Noise.GaussianWhite.PairProcess.adapted`](../../LevyIntegration/Pair/Process.lean#L62) · [`Noise.GaussianWhite.PairProcess.stopped`](../../LevyIntegration/Pair/Process.lean#L66) · [`Noise.GaussianWhite.pair_process_criterion`](../../LevyIntegration/Pair/Process.lean#L74) · [`Noise.GaussianWhite.PairProcess.cadlag`](../../LevyIntegration/Pair/Process.lean#L85) · [`Noise.MixedBasis.pair_process_iff`](../../LevyIntegration/Pair/Process.lean#L96)
- **Definitions and types** · [`Noise.GaussianWhite.PairProcess`](../../LevyIntegration/Pair/Process.lean#L22)

## [Pair.Version](../../LevyIntegration/Pair/Version.lean)

Versions of the jump and Gaussian fields.

- **Results** · [`Noise.GaussianWhite.LocalIntegral.congr_ae`](../../LevyIntegration/Pair/Version.lean#L22) · [`Noise.GaussianWhite.PairIntegral.congr_ae`](../../LevyIntegration/Pair/Version.lean#L32) · [`Noise.GaussianWhite.PairIntegral.replace`](../../LevyIntegration/Pair/Version.lean#L39)

## [Pair](../../LevyIntegration/Pair.lean)

Different predictable fields for jump and Gaussian integration.
