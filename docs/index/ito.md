# Multivariate Itô formulas, quadratic covariation and characteristics

[All topics](../../README.md#complete-declaration-index)

Names omit the leading `LevyIntegration.` namespace. Links open the declaration in its source file.

## [Calculus.Change](../../LevyIntegration/Calculus/Change.lean)

Stochastic change of variables with explicit bracket density.

- **Results** · [`Noise.IntegralLaws.unique`](../../LevyIntegration/Calculus/Change.lean#L23) · [`Noise.IntegralLaws.gradient_local`](../../LevyIntegration/Calculus/Change.lean#L27) · [`Noise.realPath_right`](../../LevyIntegration/Calculus/Change.lean#L45) · [`Noise.changeAt_of_sums`](../../LevyIntegration/Calculus/Change.lean#L55) · [`Noise.change_of_sums`](../../LevyIntegration/Calculus/Change.lean#L75) · [`Noise.IntegralLaws.changeAt`](../../LevyIntegration/Calculus/Change.lean#L97) · [`Noise.IntegralLaws.changeOfVariables`](../../LevyIntegration/Calculus/Change.lean#L112)

## [Calculus.Domination](../../LevyIntegration/Calculus/Domination.lean)

Domination by a path-dependent finite multiple of an integrable field.

- **Results** · [`Noise.PathDominated.nat`](../../LevyIntegration/Calculus/Domination.lean#L22) · [`Noise.PathDominated.smul`](../../LevyIntegration/Calculus/Domination.lean#L31) · [`Noise.admissible.of_pathDominated`](../../LevyIntegration/Calculus/Domination.lean#L40) · [`Noise.GaussianWhite.LocalIntegral.of_pathDominated`](../../LevyIntegration/Calculus/Domination.lean#L51) · [`Noise.MixedBasis.Admissible.of_pathDominated`](../../LevyIntegration/Calculus/Domination.lean#L64) · [`Noise.MixedBasis.IsIntegral.locality`](../../LevyIntegration/Calculus/Domination.lean#L70)
- **Definitions and types** · [`Noise.PathDominated`](../../LevyIntegration/Calculus/Domination.lean#L19)

## [Calculus.FirstOrder](../../LevyIntegration/Calculus/FirstOrder.lean)

Stochastic integrals of continuous functions of the left limits.

- **Results** · [`Noise.vectorPath_adapted`](../../LevyIntegration/Calculus/FirstOrder.lean#L30) · [`Noise.IntegralLaws.stepWeight`](../../LevyIntegration/Calculus/FirstOrder.lean#L35) · [`Noise.upTo_mul_left`](../../LevyIntegration/Calculus/FirstOrder.lean#L44) · [`Noise.IntegralLaws.firstOrder`](../../LevyIntegration/Calculus/FirstOrder.lean#L49)
- **Definitions and types** · [`Noise.weightedSums`](../../LevyIntegration/Calculus/FirstOrder.lean#L22)

## [Calculus.Gradient](../../LevyIntegration/Calculus/Gradient.lean)

Identification of the gradient integral with the Daniell integral.

- **Results** · [`Noise.derivativeEntry_continuous`](../../LevyIntegration/Calculus/Gradient.lean#L32) · [`Noise.derivativeEntry_sum`](../../LevyIntegration/Calculus/Gradient.lean#L36) · [`Noise.gradientField_sum`](../../LevyIntegration/Calculus/Gradient.lean#L48) · [`Noise.gradientSums_eq`](../../LevyIntegration/Calculus/Gradient.lean#L55) · [`Noise.Predictable.finset_sum`](../../LevyIntegration/Calculus/Gradient.lean#L65) · [`Noise.gradientField_predictable`](../../LevyIntegration/Calculus/Gradient.lean#L75) · [`Noise.limit_finset_sum`](../../LevyIntegration/Calculus/Gradient.lean#L83) · [`Noise.IntegralLaws.gradient`](../../LevyIntegration/Calculus/Gradient.lean#L97)
- **Definitions and types** · [`Noise.gradientField`](../../LevyIntegration/Calculus/Gradient.lean#L23) · [`Noise.derivativeEntry`](../../LevyIntegration/Calculus/Gradient.lean#L29)

## [Calculus.Increments](../../LevyIntegration/Calculus/Increments.lean)

Predictable multiples of increments with unbounded coefficients.

- **Results** · [`Noise.intervalWeight_predictable`](../../LevyIntegration/Calculus/Increments.lean#L24) · [`Noise.intervalWeight_mul`](../../LevyIntegration/Calculus/Increments.lean#L51) · [`Noise.IntegralLaws.increment`](../../LevyIntegration/Calculus/Increments.lean#L91)
- **Definitions and types** · [`Noise.intervalWeight`](../../LevyIntegration/Calculus/Increments.lean#L21)
- **Private proofs** · [`Noise.IntegralLaws.exists_weight`](../../LevyIntegration/Calculus/Increments.lean#L60) · [`Noise.IntegralLaws.weight_countable`](../../LevyIntegration/Calculus/Increments.lean#L74)

## [Calculus.Laws](../../LevyIntegration/Calculus/Laws.lean)

Common rules for scalar integration.

- **Results** · [`Noise.jump_laws`](../../LevyIntegration/Calculus/Laws.lean#L41) · [`Noise.GaussianWhite.laws`](../../LevyIntegration/Calculus/Laws.lean#L56) · [`Noise.MixedBasis.laws`](../../LevyIntegration/Calculus/Laws.lean#L71) · [`Noise.IntegralLaws.finset_sum`](../../LevyIntegration/Calculus/Laws.lean#L83)
- **Definitions and types** · [`Noise.IntegralLaws`](../../LevyIntegration/Calculus/Laws.lean#L23) · [`Noise.jumpIntegral`](../../LevyIntegration/Calculus/Laws.lean#L38)

## [Calculus.Limit](../../LevyIntegration/Calculus/Limit.lean)

Dominated convergence with a random bound uniform in the index.

- **Results** · [`Noise.predictableRegion_ae`](../../LevyIntegration/Calculus/Limit.lean#L19) · [`Noise.IntegralLaws.indicator_ae`](../../LevyIntegration/Calculus/Limit.lean#L34) · [`Noise.IntegralLaws.limit_pathwise`](../../LevyIntegration/Calculus/Limit.lean#L52)

## [Calculus.Mixed](../../LevyIntegration/Calculus/Mixed.lean)

Jacod–Shiryaev formula for the mixed basis at all times.

- **Results** · [`Noise.MixedBasis.gradient_admissible`](../../LevyIntegration/Calculus/Mixed.lean#L31) · [`Noise.MixedBasis.ito_process`](../../LevyIntegration/Calculus/Mixed.lean#L42) · [`Noise.MixedBasis.exists_ito_process`](../../LevyIntegration/Calculus/Mixed.lean#L61) · [`Noise.MixedBasis.ito_of_fields`](../../LevyIntegration/Calculus/Mixed.lean#L75)
- **Definitions and types** · [`Noise.MixedBasis.covariationDensity`](../../LevyIntegration/Calculus/Mixed.lean#L28)

## [Calculus.Poisson](../../LevyIntegration/Calculus/Poisson.lean)

Change of variables for drift and jump integrals.

- **Results** · [`Noise.gradient_admissible`](../../LevyIntegration/Calculus/Poisson.lean#L23) · [`Noise.jump_ito_process`](../../LevyIntegration/Calculus/Poisson.lean#L33) · [`Noise.exists_jump_ito_process`](../../LevyIntegration/Calculus/Poisson.lean#L54)

## [Calculus.Time](../../LevyIntegration/Calculus/Time.lean)

Extending the change-of-variables formula to all horizons.

- **Results** · [`Ito.HessianIntegrable.right`](../../LevyIntegration/Calculus/Time.lean#L45) · [`Ito.partialSum_right`](../../LevyIntegration/Calculus/Time.lean#L57) · [`Ito.changeOfVariables_of_dense`](../../LevyIntegration/Calculus/Time.lean#L73)
- **Definitions and types** · [`Ito.hessianIntegrand`](../../LevyIntegration/Calculus/Time.lean#L23) · [`Ito.hessianIntegral`](../../LevyIntegration/Calculus/Time.lean#L27) · [`Ito.HessianIntegrable`](../../LevyIntegration/Calculus/Time.lean#L31) · [`Ito.ChangeOfVariables`](../../LevyIntegration/Calculus/Time.lean#L37)

## [Calculus.Weights](../../LevyIntegration/Calculus/Weights.lean)

Left endpoint approximations of predictable weights.

- **Results** · [`Noise.leftWeight_predictable`](../../LevyIntegration/Calculus/Weights.lean#L32) · [`Noise.stepWeight_eval`](../../LevyIntegration/Calculus/Weights.lean#L53) · [`Noise.stepWeight_outside`](../../LevyIntegration/Calculus/Weights.lean#L66) · [`Noise.leftWeight_eq`](../../LevyIntegration/Calculus/Weights.lean#L78) · [`Noise.stepWeight_tendsto`](../../LevyIntegration/Calculus/Weights.lean#L85) · [`Noise.stepWeight_bounded`](../../LevyIntegration/Calculus/Weights.lean#L101)
- **Definitions and types** · [`Noise.leftWeight`](../../LevyIntegration/Calculus/Weights.lean#L24) · [`Noise.stepWeight`](../../LevyIntegration/Calculus/Weights.lean#L27)

## [Calculus.White](../../LevyIntegration/Calculus/White.lean)

Continuous change of variables for white and spatially colored noise.

- **Results** · [`Noise.GaussianWhite.gradient_finite`](../../LevyIntegration/Calculus/White.lean#L29) · [`Noise.GaussianWhite.ito_process`](../../LevyIntegration/Calculus/White.lean#L40) · [`Noise.GaussianWhite.exists_ito_process`](../../LevyIntegration/Calculus/White.lean#L67) · [`Noise.GaussianWhite.colored_ito_process`](../../LevyIntegration/Calculus/White.lean#L82)
- **Definitions and types** · [`Noise.GaussianWhite.covariationDensity`](../../LevyIntegration/Calculus/White.lean#L27)

## [Calculus](../../LevyIntegration/Calculus.lean)

Collects the imports for this topic.


## [Characteristics.Accumulated](../../LevyIntegration/Characteristics/Accumulated.lean)

Predictability of accumulated compensating integrals.

- **Results** · [`Noise.predictable_cumulative`](../../LevyIntegration/Characteristics/Accumulated.lean#L18) · [`Noise.MarkedPredictable.adapted`](../../LevyIntegration/Characteristics/Accumulated.lean#L81) · [`Noise.MarkedPredictable.accumulated`](../../LevyIntegration/Characteristics/Accumulated.lean#L105)

## [Characteristics.Compensation](../../LevyIntegration/Characteristics/Compensation.lean)

Compensation of actual vector jumps.

- **Results** · [`Noise.PredictableTest.marked`](../../LevyIntegration/Characteristics/Compensation.lean#L29) · [`Noise.jumpImage_compensation`](../../LevyIntegration/Characteristics/Compensation.lean#L40) · [`Noise.jumpImage_aemeasurable`](../../LevyIntegration/Characteristics/Compensation.lean#L46) · [`Noise.jumpImage_measurable`](../../LevyIntegration/Characteristics/Compensation.lean#L51) · [`Noise.jumpImage_formula`](../../LevyIntegration/Characteristics/Compensation.lean#L56) · [`Noise.jumpMeasure_aemeasurable`](../../LevyIntegration/Characteristics/Compensation.lean#L64) · [`Noise.jumpCompensator_measurable`](../../LevyIntegration/Characteristics/Compensation.lean#L68) · [`Noise.jumpCompensator_formula`](../../LevyIntegration/Characteristics/Compensation.lean#L72) · [`Noise.jumpMeasure_compensation`](../../LevyIntegration/Characteristics/Compensation.lean#L79) · [`Noise.jumpImage_actual`](../../LevyIntegration/Characteristics/Compensation.lean#L86) · [`Noise.jumpMeasure_actual`](../../LevyIntegration/Characteristics/Compensation.lean#L113) · [`Noise.actual_compensation`](../../LevyIntegration/Characteristics/Compensation.lean#L122)

## [Characteristics.Drift](../../LevyIntegration/Characteristics/Drift.lean)

Predictability of drift and continuous bracket, including exceptional paths.

- **Results** · [`Noise.Predictable.accumulated_test`](../../LevyIntegration/Characteristics/Drift.lean#L20) · [`Noise.Predictable.accumulated_value`](../../LevyIntegration/Characteristics/Drift.lean#L41) · [`Noise.driftPart_predictable`](../../LevyIntegration/Characteristics/Drift.lean#L64) · [`Noise.GaussianWhite.bracket_predictable`](../../LevyIntegration/Characteristics/Drift.lean#L73)

## [Characteristics.Image](../../LevyIntegration/Characteristics/Image.lean)

Jump images of the sampled and compensating measures.

- **Results** · [`SimpleSample.lintegral_slices`](../../LevyIntegration/Characteristics/Image.lean#L14) · [`Noise.timeVector_measurable`](../../LevyIntegration/Characteristics/Image.lean#L59) · [`Noise.offZero_zero`](../../LevyIntegration/Characteristics/Image.lean#L78) · [`Noise.PredictableTest.offZero`](../../LevyIntegration/Characteristics/Image.lean#L88) · [`Noise.PredictableTest.section_measurable`](../../LevyIntegration/Characteristics/Image.lean#L93) · [`Noise.lintegral_jumpImage`](../../LevyIntegration/Characteristics/Image.lean#L102)
- **Definitions and types** · [`Noise.timeVector`](../../LevyIntegration/Characteristics/Image.lean#L56) · [`Noise.jumpImage`](../../LevyIntegration/Characteristics/Image.lean#L65) · [`Noise.jumpMeasure`](../../LevyIntegration/Characteristics/Image.lean#L68) · [`Noise.jumpCompensator`](../../LevyIntegration/Characteristics/Image.lean#L71) · [`Noise.offZero`](../../LevyIntegration/Characteristics/Image.lean#L74) · [`Noise.PredictableTest`](../../LevyIntegration/Characteristics/Image.lean#L81)

## [Characteristics.Large](../../LevyIntegration/Characteristics/Large.lean)

Truncation of observed jumps and the canonical decomposition.

- **Results** · [`Noise.sum_of_large_slices`](../../LevyIntegration/Characteristics/Large.lean#L19) · [`Noise.largePart_hasSum`](../../LevyIntegration/Characteristics/Large.lean#L39) · [`Noise.GaussianWhite.PairProcess.components_right`](../../LevyIntegration/Characteristics/Large.lean#L59) · [`Noise.GaussianWhite.PairProcess.canonical_decomposition`](../../LevyIntegration/Characteristics/Large.lean#L66) · [`Noise.MixedBasis.IsProcess.components_right`](../../LevyIntegration/Characteristics/Large.lean#L85) · [`Noise.MixedBasis.IsProcess.canonical_decomposition`](../../LevyIntegration/Characteristics/Large.lean#L91)

## [Characteristics.Martingale](../../LevyIntegration/Characteristics/Martingale.lean)

Common localization of continuous and purely discontinuous parts.

- **Results** · [`Noise.mass_stopAt_le_of_le`](../../LevyIntegration/Characteristics/Martingale.lean#L20) · [`Noise.GaussianWhite.PairProcess.martingale_of_bounds`](../../LevyIntegration/Characteristics/Martingale.lean#L41) · [`Noise.GaussianWhite.PairProcess.martingalePart_zero`](../../LevyIntegration/Characteristics/Martingale.lean#L54) · [`Noise.GaussianWhite.PairProcess.local_square`](../../LevyIntegration/Characteristics/Martingale.lean#L60) · [`Noise.MixedBasis.IsProcess.martingale_of_bounds`](../../LevyIntegration/Characteristics/Martingale.lean#L100) · [`Noise.MixedBasis.IsProcess.martingalePart_zero`](../../LevyIntegration/Characteristics/Martingale.lean#L105) · [`Noise.MixedBasis.IsProcess.local_square`](../../LevyIntegration/Characteristics/Martingale.lean#L108)
- **Definitions and types** · [`Noise.martingalePart`](../../LevyIntegration/Characteristics/Martingale.lean#L34)

## [Characteristics.Matrix](../../LevyIntegration/Characteristics/Matrix.lean)

Positive semidefinite increments of the continuous bracket matrix.

- **Results** · [`Noise.GaussianWhite.bracket_regular`](../../LevyIntegration/Characteristics/Matrix.lean#L22) · [`Noise.GaussianWhite.bracket_psd`](../../LevyIntegration/Characteristics/Matrix.lean#L63)

## [Characteristics.Predictable](../../LevyIntegration/Characteristics/Predictable.lean)

The compensator of the vector jump measure.

- **Results** · [`Noise.jumpImage_predictable`](../../LevyIntegration/Characteristics/Predictable.lean#L28) · [`Noise.jumpCompensator_predictable`](../../LevyIntegration/Characteristics/Predictable.lean#L46) · [`Noise.isJumpCompensator_jumpImage`](../../LevyIntegration/Characteristics/Predictable.lean#L64) · [`Noise.isJumpCompensator_of_jumps`](../../LevyIntegration/Characteristics/Predictable.lean#L74) · [`Noise.isJumpCompensator`](../../LevyIntegration/Characteristics/Predictable.lean#L80) · [`Noise.MixedBasis.isJumpCompensator`](../../LevyIntegration/Characteristics/Predictable.lean#L86)
- **Definitions and types** · [`Noise.accumulatedTest`](../../LevyIntegration/Characteristics/Predictable.lean#L24) · [`Noise.IsJumpCompensator`](../../LevyIntegration/Characteristics/Predictable.lean#L53)

## [Characteristics.Small](../../LevyIntegration/Characteristics/Small.lean)

Local compensation of the small jumps with the canonical truncation.

- **Results** · [`Noise.IsIntegralProcess.small_local_marked`](../../LevyIntegration/Characteristics/Small.lean#L18) · [`Noise.driftPart_adapted`](../../LevyIntegration/Characteristics/Small.lean#L52) · [`Noise.IsIntegralProcess.large_adapted`](../../LevyIntegration/Characteristics/Small.lean#L58) · [`Noise.IsIntegralProcess.large_cadlag`](../../LevyIntegration/Characteristics/Small.lean#L68)

## [Characteristics.Triplet](../../LevyIntegration/Characteristics/Triplet.lean)

Characteristics of finite families of space–time Lévy integrals.

- **Results** · [`Noise.driftPart_zero`](../../LevyIntegration/Characteristics/Triplet.lean#L40) · [`Noise.decomposition_of_local`](../../LevyIntegration/Characteristics/Triplet.lean#L45) · [`Noise.IsIntegralProcess.decomposition`](../../LevyIntegration/Characteristics/Triplet.lean#L58) · [`Noise.GaussianWhite.PairProcess.decomposition`](../../LevyIntegration/Characteristics/Triplet.lean#L65) · [`Noise.MixedBasis.IsProcess.decomposition`](../../LevyIntegration/Characteristics/Triplet.lean#L73) · [`Noise.characteristics`](../../LevyIntegration/Characteristics/Triplet.lean#L95) · [`Noise.GaussianWhite.pair_characteristics`](../../LevyIntegration/Characteristics/Triplet.lean#L109) · [`Noise.MixedBasis.characteristics`](../../LevyIntegration/Characteristics/Triplet.lean#L136)
- **Definitions and types** · [`Noise.TruncatedDecomposition`](../../LevyIntegration/Characteristics/Triplet.lean#L27) · [`Noise.HasCharacteristics`](../../LevyIntegration/Characteristics/Triplet.lean#L80)

## [Characteristics.Variation](../../LevyIntegration/Characteristics/Variation.lean)

Finite variation of the canonical drift and large jump sum.

- **Results** · [`Noise.cumulative_variation`](../../LevyIntegration/Characteristics/Variation.lean#L19) · [`Noise.finite_variation`](../../LevyIntegration/Characteristics/Variation.lean#L47) · [`Noise.driftPart_stopped`](../../LevyIntegration/Characteristics/Variation.lean#L62) · [`Noise.largePart_stopped`](../../LevyIntegration/Characteristics/Variation.lean#L67) · [`Noise.LocallyAdmissible.finite_variation`](../../LevyIntegration/Characteristics/Variation.lean#L72) · [`Noise.LocallyAdmissible.drift_continuous`](../../LevyIntegration/Characteristics/Variation.lean#L90)

## [Characteristics](../../LevyIntegration/Characteristics.lean)

Collects the imports for this topic.


## [Ito.Centered](../../LevyIntegration/Ito/Centered.lean)

Finite-variation formula in the notation of the integral process.

- **Results** · [`Noise.intensity_nonpositive_time`](../../LevyIntegration/Ito/Centered.lean#L18) · [`Noise.RealPredictable.ito_centered`](../../LevyIntegration/Ito/Centered.lean#L31)

## [Ito.Chain](../../LevyIntegration/Ito/Chain.lean)

Deterministic change of variables for a difference of cumulative integrals.

- **Results** · [`Ito.timePrimitive_change_of_variables_two`](../../LevyIntegration/Ito/Chain.lean#L17) · [`Ito.timePrimitive_change_of_variables`](../../LevyIntegration/Ito/Chain.lean#L95)

## [Ito.Covariation](../../LevyIntegration/Ito/Covariation.lean)

Pathwise multivariate Itô formula with jumps and a continuous bracket.

- **Results** · [`Ito.EnergyAlong.ito_limit`](../../LevyIntegration/Ito/Covariation.lean#L40) · [`Ito.HasCovariation.ito_limit`](../../LevyIntegration/Ito/Covariation.lean#L71) · [`Ito.HasCovariation.ito`](../../LevyIntegration/Ito/Covariation.lean#L81) · [`Ito.ito_in_measure`](../../LevyIntegration/Ito/Covariation.lean#L94)
- **Definitions and types** · [`Ito.gradientSums`](../../LevyIntegration/Ito/Covariation.lean#L24)
- **Private proofs** · [`Ito.taylor_telescope`](../../LevyIntegration/Ito/Covariation.lean#L28)

## [Ito.CovariationGrid](../../LevyIntegration/Ito/CovariationGrid.lean)

Isolation of large increments and summability of jumps along grids.

- **Results** · [`Ito.EnergyAlong.summable_jumps`](../../LevyIntegration/Ito/CovariationGrid.lean#L144) · [`Ito.BoundedGridEnergy.summable_jumps`](../../LevyIntegration/Ito/CovariationGrid.lean#L162) · [`Ito.EnergyAlong.summable_sq`](../../LevyIntegration/Ito/CovariationGrid.lean#L170) · [`Ito.BoundedGridEnergy.summable_sq`](../../LevyIntegration/Ito/CovariationGrid.lean#L180) · [`Ito.EnergyAlong.secondError_limit`](../../LevyIntegration/Ito/CovariationGrid.lean#L186) · [`Ito.BoundedGridEnergy.secondError_limit`](../../LevyIntegration/Ito/CovariationGrid.lean#L234)
- **Definitions and types** · [`Ito.cellValue`](../../LevyIntegration/Ito/CovariationGrid.lean#L25) · [`Ito.gridSum`](../../LevyIntegration/Ito/CovariationGrid.lean#L28) · [`Ito.jumpValue`](../../LevyIntegration/Ito/CovariationGrid.lean#L31) · [`Ito.BoundedGridEnergy`](../../LevyIntegration/Ito/CovariationGrid.lean#L35) · [`Ito.EnergyAlong`](../../LevyIntegration/Ito/CovariationGrid.lean#L138)
- **Private proofs** · [`Ito.jumpIndex_spec`](../../LevyIntegration/Ito/CovariationGrid.lean#L40) · [`Ito.jumpIndex_subset`](../../LevyIntegration/Ito/CovariationGrid.lean#L45) · [`Ito.jumpIndex_injective`](../../LevyIntegration/Ito/CovariationGrid.lean#L51) · [`Ito.jumpIndex_sum`](../../LevyIntegration/Ito/CovariationGrid.lean#L72) · [`Ito.controlled_cells`](../../LevyIntegration/Ito/CovariationGrid.lean#L86) · [`Ito.cell_bound`](../../LevyIntegration/Ito/CovariationGrid.lean#L122)
- **Private definitions** · [`Ito.jumpIndex`](../../LevyIntegration/Ito/CovariationGrid.lean#L38)

## [Ito.CovariationMatrix](../../LevyIntegration/Ito/CovariationMatrix.lean)

Atomless continuous bracket, matrix densities and contraction.

- **Results** · [`Ito.ContinuousBracket.continuous_entry`](../../LevyIntegration/Ito/CovariationMatrix.lean#L32) · [`Ito.HasCovariation.entry_limit`](../../LevyIntegration/Ito/CovariationMatrix.lean#L60) · [`Ito.energyAlong_of_diagonal`](../../LevyIntegration/Ito/CovariationMatrix.lean#L74) · [`Ito.bounded_energy_of_diagonal`](../../LevyIntegration/Ito/CovariationMatrix.lean#L95) · [`Ito.HasCovariation.bounded_energy`](../../LevyIntegration/Ito/CovariationMatrix.lean#L100) · [`Ito.EnergyAlong.summable_product`](../../LevyIntegration/Ito/CovariationMatrix.lean#L103) · [`Ito.HasCovariation.summable_product`](../../LevyIntegration/Ito/CovariationMatrix.lean#L120) · [`Ito.EnergyAlong.bilinear_limit`](../../LevyIntegration/Ito/CovariationMatrix.lean#L151) · [`Ito.HasCovariation.bilinear_limit`](../../LevyIntegration/Ito/CovariationMatrix.lean#L190)
- **Definitions and types** · [`Ito.ContinuousBracket`](../../LevyIntegration/Ito/CovariationMatrix.lean#L23) · [`Ito.ContinuousBracket.entry`](../../LevyIntegration/Ito/CovariationMatrix.lean#L29) · [`Ito.coordinateProduct`](../../LevyIntegration/Ito/CovariationMatrix.lean#L38) · [`Ito.ContinuousBracket.weighted`](../../LevyIntegration/Ito/CovariationMatrix.lean#L41) · [`Ito.HasCovariation`](../../LevyIntegration/Ito/CovariationMatrix.lean#L49) · [`Ito.ContinuousBracket.contract`](../../LevyIntegration/Ito/CovariationMatrix.lean#L128) · [`Ito.bilinearStep`](../../LevyIntegration/Ito/CovariationMatrix.lean#L132)
- **Private proofs** · [`Ito.expand_bilinear`](../../LevyIntegration/Ito/CovariationMatrix.lean#L135)

## [Ito.CovariationRaw](../../LevyIntegration/Ito/CovariationRaw.lean)

Gradient and Hessian limits from unweighted interval products.

- **Results** · [`Ito.HasRawCovariation.along`](../../LevyIntegration/Ito/CovariationRaw.lean#L42) · [`Ito.HasRawCovariationAlong.bounded_energy`](../../LevyIntegration/Ito/CovariationRaw.lean#L46) · [`Ito.HasRawCovariation.bounded_energy`](../../LevyIntegration/Ito/CovariationRaw.lean#L62) · [`Ito.HasRawCovariationAlong.weighted`](../../LevyIntegration/Ito/CovariationRaw.lean#L77) · [`Ito.HasRawCovariationAlong.ito_limit`](../../LevyIntegration/Ito/CovariationRaw.lean#L106) · [`Ito.HasRawCovariation.weighted`](../../LevyIntegration/Ito/CovariationRaw.lean#L115) · [`Ito.HasRawCovariation.ito`](../../LevyIntegration/Ito/CovariationRaw.lean#L122)
- **Definitions and types** · [`Ito.incrementProduct`](../../LevyIntegration/Ito/CovariationRaw.lean#L24) · [`Ito.HasRawCovariationAlong`](../../LevyIntegration/Ito/CovariationRaw.lean#L27) · [`Ito.HasRawCovariation`](../../LevyIntegration/Ito/CovariationRaw.lean#L34)
- **Private proofs** · [`Ito.product_mul`](../../LevyIntegration/Ito/CovariationRaw.lean#L67) · [`Ito.incrementProduct_bound`](../../LevyIntegration/Ito/CovariationRaw.lean#L70)

## [Ito.CovariationStep](../../LevyIntegration/Ito/CovariationStep.lean)

Step approximations with compatible left and right limits.

- **Results** · [`Ito.approx_steps`](../../LevyIntegration/Ito/CovariationStep.lean#L29)
- **Definitions and types** · [`Ito.StepPair`](../../LevyIntegration/Ito/CovariationStep.lean#L21)

## [Ito.CovariationTaylor](../../LevyIntegration/Ito/CovariationTaylor.lean)

Second-order Taylor remainder on bounded state sets.

- **Results** · [`Ito.continuous_hessian`](../../LevyIntegration/Ito/CovariationTaylor.lean#L36) · [`Ito.continuous_secondError`](../../LevyIntegration/Ito/CovariationTaylor.lean#L39) · [`Ito.secondError_bound`](../../LevyIntegration/Ito/CovariationTaylor.lean#L47) · [`Ito.secondError_uniform`](../../LevyIntegration/Ito/CovariationTaylor.lean#L93) · [`Ito.secondError_growth`](../../LevyIntegration/Ito/CovariationTaylor.lean#L112)
- **Definitions and types** · [`Ito.BilinearForm`](../../LevyIntegration/Ito/CovariationTaylor.lean#L24) · [`Ito.hessian`](../../LevyIntegration/Ito/CovariationTaylor.lean#L27) · [`Ito.nonlinear`](../../LevyIntegration/Ito/CovariationTaylor.lean#L30) · [`Ito.secondError`](../../LevyIntegration/Ito/CovariationTaylor.lean#L33)

## [Ito.CovariationWeight](../../LevyIntegration/Ito/CovariationWeight.lean)

Passage from interval products to càdlàg weights.

- **Results** · [`Ito.IntervalLimits.along`](../../LevyIntegration/Ito/CovariationWeight.lean#L32) · [`Ito.IntervalLimitsAlong.weighted`](../../LevyIntegration/Ito/CovariationWeight.lean#L103) · [`Ito.IntervalLimits.weighted`](../../LevyIntegration/Ito/CovariationWeight.lean#L164)
- **Definitions and types** · [`Ito.taggedSum`](../../LevyIntegration/Ito/CovariationWeight.lean#L17) · [`Ito.IntervalLimitsAlong`](../../LevyIntegration/Ito/CovariationWeight.lean#L22) · [`Ito.IntervalLimits`](../../LevyIntegration/Ito/CovariationWeight.lean#L29)
- **Private proofs** · [`Ito.IntervalLimitsAlong.step`](../../LevyIntegration/Ito/CovariationWeight.lean#L36) · [`Ito.taggedSum_dist`](../../LevyIntegration/Ito/CovariationWeight.lean#L87)

## [Ito.Grid](../../LevyIntegration/Ito/Grid.lean)

Time partitions and convergence of cell integrals.

- **Results** · [`Ito.itoNode_zero`](../../LevyIntegration/Ito/Grid.lean#L19) · [`Ito.itoNode_last`](../../LevyIntegration/Ito/Grid.lean#L20) · [`Ito.itoNode_succ`](../../LevyIntegration/Ito/Grid.lean#L24) · [`Ito.itoNode_mono`](../../LevyIntegration/Ito/Grid.lean#L27) · [`Ito.itoMesh_tendsto`](../../LevyIntegration/Ito/Grid.lean#L31) · [`Ito.itoNode_mem`](../../LevyIntegration/Ito/Grid.lean#L51) · [`Ito.grid_enclosing_tendsto`](../../LevyIntegration/Ito/Grid.lean#L56) · [`Ito.grid_cell_integrals_tendsto`](../../LevyIntegration/Ito/Grid.lean#L80)
- **Definitions and types** · [`Ito.itoMesh`](../../LevyIntegration/Ito/Grid.lean#L16) · [`Ito.itoNode`](../../LevyIntegration/Ito/Grid.lean#L17)
- **Private proofs** · [`Ito.grid_cell`](../../LevyIntegration/Ito/Grid.lean#L35) · [`Ito.grid_cell_unique`](../../LevyIntegration/Ito/Grid.lean#L42)

## [Ito.JumpRemainder](../../LevyIntegration/Ito/JumpRemainder.lean)

Quadratic jump sums and absolute convergence of the scalar Itô correction.

- **Results** · [`Ito.remainder_bound`](../../LevyIntegration/Ito/JumpRemainder.lean#L27) · [`Ito.summable_jumpRemainder`](../../LevyIntegration/Ito/JumpRemainder.lean#L53) · [`Noise.RealPredictable.exists_ito_jumps`](../../LevyIntegration/Ito/JumpRemainder.lean#L89)
- **Definitions and types** · [`Ito.jumpRemainder`](../../LevyIntegration/Ito/JumpRemainder.lean#L23)

## [Ito.Linear](../../LevyIntegration/Ito/Linear.lean)

Predictability and convergence of the linear term.

- **Results** · [`Ito.WindowItoTest.measurable_weight`](../../LevyIntegration/Ito/Linear.lean#L26) · [`Ito.WindowItoTest.linear_predictable`](../../LevyIntegration/Ito/Linear.lean#L33) · [`Ito.WindowItoTest.linear_bound`](../../LevyIntegration/Ito/Linear.lean#L46) · [`Ito.WindowItoTest.linear_second`](../../LevyIntegration/Ito/Linear.lean#L58) · [`Ito.WindowItoTest.continuous_vx`](../../LevyIntegration/Ito/Linear.lean#L63) · [`Ito.WindowItoTest.linear_tendsto`](../../LevyIntegration/Ito/Linear.lean#L71) · [`Ito.WindowItoTest.linear_limit`](../../LevyIntegration/Ito/Linear.lean#L87)
- **Definitions and types** · [`Ito.WindowItoTest.weight`](../../LevyIntegration/Ito/Linear.lean#L23) · [`Ito.WindowItoTest.linear`](../../LevyIntegration/Ito/Linear.lean#L30)

## [Ito.Local](../../LevyIntegration/Ito/Local.lean)

Spatial localization for arbitrary scalar C² functions.

- **Results** · [`Noise.RealPredictable.ito_C2`](../../LevyIntegration/Ito/Local.lean#L82)
- **Definitions and types** · [`Ito.linearPart`](../../LevyIntegration/Ito/Local.lean#L43)
- **Private proofs** · [`Ito.cutoff_exists`](../../LevyIntegration/Ito/Local.lean#L24) · [`Ito.local_identity`](../../LevyIntegration/Ito/Local.lean#L47)

## [Ito.Nodes](../../LevyIntegration/Ito/Nodes.lean)

Rounding interval endpoints and estimating the bracket error on grid nodes.

- **Results** · [`Ito.rawAlong_of_bracketError`](../../LevyIntegration/Ito/Nodes.lean#L174)
- **Definitions and types** · [`Ito.bracketError`](../../LevyIntegration/Ito/Nodes.lean#L82)
- **Private proofs** · [`Ito.round_node`](../../LevyIntegration/Ito/Nodes.lean#L24) · [`Ito.cuts`](../../LevyIntegration/Ito/Nodes.lean#L39) · [`Ito.interval_limit`](../../LevyIntegration/Ito/Nodes.lean#L53) · [`Ito.norm_le_bracketError`](../../LevyIntegration/Ito/Nodes.lean#L91) · [`Ito.energy_of_bracketError`](../../LevyIntegration/Ito/Nodes.lean#L105) · [`Ito.interval_of_bracketError`](../../LevyIntegration/Ito/Nodes.lean#L129)

## [Ito.Passage](../../LevyIntegration/Ito/Passage.lean)

Convergence of the time integral and the jump correction.

- **Results** · [`Ito.WindowItoTest.time_limit`](../../LevyIntegration/Ito/Passage.lean#L28) · [`Ito.WindowItoTest.jump_limit`](../../LevyIntegration/Ito/Passage.lean#L70)
- **Definitions and types** · [`Ito.WindowItoTest.LocallyQuadratic`](../../LevyIntegration/Ito/Passage.lean#L24)
- **Private proofs** · [`Ito.WindowItoTest.bound_on_path`](../../LevyIntegration/Ito/Passage.lean#L47)

## [Ito.Poisson](../../LevyIntegration/Ito/Poisson.lean)

The finite-variation Itô identity for compensated marked fields.

- **Results** · [`Ito.measurable_prelimit`](../../LevyIntegration/Ito/Poisson.lean#L26) · [`Ito.WindowItoTest.remainder_le`](../../LevyIntegration/Ito/Poisson.lean#L43) · [`Noise.fvPath_left`](../../LevyIntegration/Ito/Poisson.lean#L68) · [`Noise.fvPath_jump`](../../LevyIntegration/Ito/Poisson.lean#L74) · [`Noise.sliceValue_zero_intensity`](../../LevyIntegration/Ito/Poisson.lean#L82) · [`Noise.RealPredictable.ito_finiteVariation`](../../LevyIntegration/Ito/Poisson.lean#L104) · [`Noise.ito_finiteVariation`](../../LevyIntegration/Ito/Poisson.lean#L185)
- **Definitions and types** · [`Ito.WindowItoTest.remainder`](../../LevyIntegration/Ito/Poisson.lean#L40) · [`Noise.fvPath`](../../LevyIntegration/Ito/Poisson.lean#L61) · [`Noise.fvLeft`](../../LevyIntegration/Ito/Poisson.lean#L65) · [`Noise.itoLinear`](../../LevyIntegration/Ito/Poisson.lean#L97)

## [Ito.Primitive](../../LevyIntegration/Ito/Primitive.lean)

One-sided limits and increments of cumulative integrals.

- **Results** · [`Ito.timePrimitive_sub_prelimit`](../../LevyIntegration/Ito/Primitive.lean#L24) · [`Ito.timePrimitive_sub`](../../LevyIntegration/Ito/Primitive.lean#L31) · [`Ito.timePrimitive_left`](../../LevyIntegration/Ito/Primitive.lean#L38) · [`Ito.timePrimitive_right`](../../LevyIntegration/Ito/Primitive.lean#L60)
- **Definitions and types** · [`Ito.timePrimitive`](../../LevyIntegration/Ito/Primitive.lean#L18) · [`Ito.timePrelimit`](../../LevyIntegration/Ito/Primitive.lean#L21)

## [Ito.Probability](../../LevyIntegration/Ito/Probability.lean)

Itô formula under convergence in probability of weighted quadratic sums.

- **Results** · [`Ito.CovariationInMeasure.ito_limit`](../../LevyIntegration/Ito/Probability.lean#L92) · [`Ito.CovariationInMeasure.ito`](../../LevyIntegration/Ito/Probability.lean#L102) · [`Ito.measurable_gradientSums`](../../LevyIntegration/Ito/Probability.lean#L116) · [`Ito.CovariationInMeasure.exists_ito`](../../LevyIntegration/Ito/Probability.lean#L127)
- **Definitions and types** · [`Ito.CovariationInMeasure`](../../LevyIntegration/Ito/Probability.lean#L47) · [`Ito.itoDifference`](../../LevyIntegration/Ito/Probability.lean#L59)
- **Private proofs** · [`Ito.common_subsequence`](../../LevyIntegration/Ito/Probability.lean#L22) · [`Ito.CovariationInMeasure.extract`](../../LevyIntegration/Ito/Probability.lean#L62)

## [Ito.RawProbability](../../LevyIntegration/Ito/RawProbability.lean)

Itô formula from unweighted coordinate sums in probability.

- **Results** · [`Ito.RawCovariationInMeasure.extract`](../../LevyIntegration/Ito/RawProbability.lean#L31) · [`Ito.RawCovariationInMeasure.weighted`](../../LevyIntegration/Ito/RawProbability.lean#L39) · [`Ito.RawCovariationInMeasure.ito`](../../LevyIntegration/Ito/RawProbability.lean#L64)
- **Definitions and types** · [`Ito.RawCovariationInMeasure`](../../LevyIntegration/Ito/RawProbability.lean#L24)

## [Ito.Scalar](../../LevyIntegration/Ito/Scalar.lean)

Simultaneous identity for scalar C² functions with bounded first derivative.

- **Results** · [`Ito.hasSum_of_dense`](../../LevyIntegration/Ito/Scalar.lean#L21) · [`Ito.scalarTest_quadratic`](../../LevyIntegration/Ito/Scalar.lean#L80) · [`Noise.RealPredictable.itoGradient`](../../LevyIntegration/Ito/Scalar.lean#L101) · [`Noise.itoGradient_second`](../../LevyIntegration/Ito/Scalar.lean#L106) · [`Noise.RealPredictable.ito_scalar`](../../LevyIntegration/Ito/Scalar.lean#L117)
- **Definitions and types** · [`Ito.scalarTest`](../../LevyIntegration/Ito/Scalar.lean#L63) · [`Noise.itoGradient`](../../LevyIntegration/Ito/Scalar.lean#L98)

## [Ito.Square](../../LevyIntegration/Ito/Square.lean)

Scalar time-dependent Itô identity for compensated L² integrals.

- **Results** · [`Noise.RealPredictable.marked_approximation`](../../LevyIntegration/Ito/Square.lean#L25) · [`Noise.RealPredictable.ito_L2`](../../LevyIntegration/Ito/Square.lean#L53)

## [Ito.Test](../../LevyIntegration/Ito/Test.lean)

Time-dependent tests with bounded derivatives and their spatial secants.

- **Results** · [`Ito.WindowItoTest.secant_self`](../../LevyIntegration/Ito/Test.lean#L40) · [`Ito.WindowItoTest.norm_secant`](../../LevyIntegration/Ito/Test.lean#L43) · [`Ito.WindowItoTest.secant_mul_sub`](../../LevyIntegration/Ito/Test.lean#L48) · [`Ito.WindowItoTest.tendsto_secant`](../../LevyIntegration/Ito/Test.lean#L67)
- **Definitions and types** · [`Ito.WindowItoTest`](../../LevyIntegration/Ito/Test.lean#L18) · [`Ito.WindowItoTest.secant`](../../LevyIntegration/Ito/Test.lean#L38)

## [Ito](../../LevyIntegration/Ito.lean)

Itô formulas for marked integrals and càdlàg paths with quadratic covariation.


## [Quadratic.Approximation](../../LevyIntegration/Quadratic/Approximation.lean)

Stability of grid variation under small squared increments.

- **Results** · [`Ito.GridVariation.extract`](../../LevyIntegration/Quadratic/Approximation.lean#L49) · [`Ito.gridVariation_of_subseq`](../../LevyIntegration/Quadratic/Approximation.lean#L55) · [`Ito.gridVariation_of_approximation`](../../LevyIntegration/Quadratic/Approximation.lean#L67)
- **Private proofs** · [`Ito.qsum_expand`](../../LevyIntegration/Quadratic/Approximation.lean#L16) · [`Ito.small_error`](../../LevyIntegration/Quadratic/Approximation.lean#L26)

## [Quadratic.Atomic](../../LevyIntegration/Quadratic/Atomic.lean)

Quadratic variation of an absolutely summable series of jumps.

- **Results** · [`Ito.prefixError_atomic`](../../LevyIntegration/Quadratic/Atomic.lean#L75)
- **Private proofs** · [`Ito.primitive_bound`](../../LevyIntegration/Quadratic/Atomic.lean#L18) · [`Ito.defect_limit`](../../LevyIntegration/Quadratic/Atomic.lean#L26) · [`Ito.cell_error`](../../LevyIntegration/Quadratic/Atomic.lean#L60)
- **Private definitions** · [`Ito.cellDefect`](../../LevyIntegration/Quadratic/Atomic.lean#L23)

## [Quadratic.Clamp](../../LevyIntegration/Quadratic/Clamp.lean)

From convergence at fixed times to convergence at moving grid nodes.

- **Results** · [`Ito.qsum_le_clampSum`](../../LevyIntegration/Quadratic/Clamp.lean#L29) · [`Ito.prefixError_of_clampSum`](../../LevyIntegration/Quadratic/Clamp.lean#L103)
- **Definitions and types** · [`Ito.clampSum`](../../LevyIntegration/Quadratic/Clamp.lean#L17)
- **Private proofs** · [`Ito.qsum_before`](../../LevyIntegration/Quadratic/Clamp.lean#L20) · [`Ito.clampSum_after`](../../LevyIntegration/Quadratic/Clamp.lean#L35) · [`Ito.clampSum_le_qsum`](../../LevyIntegration/Quadratic/Clamp.lean#L46) · [`Ito.coarse_bounds`](../../LevyIntegration/Quadratic/Clamp.lean#L78)

## [Quadratic.Combined](../../LevyIntegration/Quadratic/Combined.lean)

Quadratic variation with jumps and a continuous summand.

- **Results** · [`Noise.IsIntegralProcess.gridVariation_add`](../../LevyIntegration/Quadratic/Combined.lean#L93) · [`Noise.IsIntegralProcess.gridVariation`](../../LevyIntegration/Quadratic/Combined.lean#L115)
- **Private proofs** · [`Noise.cutoff_small_eq`](../../LevyIntegration/Quadratic/Combined.lean#L21) · [`Noise.cutoff_residual`](../../LevyIntegration/Quadratic/Combined.lean#L39) · [`Noise.cutoff_gridVariation`](../../LevyIntegration/Quadratic/Combined.lean#L54) · [`Noise.bounded_gridVariation`](../../LevyIntegration/Quadratic/Combined.lean#L71)

## [Quadratic.Continuous](../../LevyIntegration/Quadratic/Continuous.lean)

Quadratic variation with a continuous limiting clock.

- **Results** · [`Ito.finite_max_inMeasure`](../../LevyIntegration/Quadratic/Continuous.lean#L16) · [`Ito.gridVariation_of_continuous`](../../LevyIntegration/Quadratic/Continuous.lean#L41)

## [Quadratic.Cover](../../LevyIntegration/Quadratic/Cover.lean)

Localization and uniform convergence of time primitives.

- **Results** · [`Ito.qsum_congr`](../../LevyIntegration/Quadratic/Cover.lean#L17) · [`Ito.prefixError_congr`](../../LevyIntegration/Quadratic/Cover.lean#L23) · [`Ito.gridVariation_of_cover`](../../LevyIntegration/Quadratic/Cover.lean#L33) · [`Ito.primitive_uniform`](../../LevyIntegration/Quadratic/Cover.lean#L46)

## [Quadratic.Cutoff](../../LevyIntegration/Quadratic/Cutoff.lean)

Variation of the finite-activity approximations.

- **Results** · [`Noise.base_time_null`](../../LevyIntegration/Quadratic/Cutoff.lean#L19) · [`Noise.timeInterval_toNNReal`](../../LevyIntegration/Quadratic/Cutoff.lean#L24) · [`Noise.driftPart_eq`](../../LevyIntegration/Quadratic/Cutoff.lean#L29) · [`Noise.largePart_cumulative`](../../LevyIntegration/Quadratic/Cutoff.lean#L40) · [`Noise.jumpSquare_cumulative`](../../LevyIntegration/Quadratic/Cutoff.lean#L46) · [`Noise.cutoffPath_eq`](../../LevyIntegration/Quadratic/Cutoff.lean#L59) · [`Noise.cutoffSquare_measurable`](../../LevyIntegration/Quadratic/Cutoff.lean#L75) · [`Noise.cutoffSquare_uniform`](../../LevyIntegration/Quadratic/Cutoff.lean#L86) · [`Noise.cutoff_prefix`](../../LevyIntegration/Quadratic/Cutoff.lean#L101)
- **Definitions and types** · [`Noise.cutoffPath`](../../LevyIntegration/Quadratic/Cutoff.lean#L53) · [`Noise.cutoffSquare`](../../LevyIntegration/Quadratic/Cutoff.lean#L56)

## [Quadratic.Density](../../LevyIntegration/Quadratic/Density.lean)

Time density of the Gaussian covariation.

- **Results** · [`Noise.measurableSet_slab`](../../LevyIntegration/Quadratic/Density.lean#L20) · [`Noise.slab_mono`](../../LevyIntegration/Quadratic/Density.lean#L23) · [`Noise.restrict_slab`](../../LevyIntegration/Quadratic/Density.lean#L26) · [`Noise.slab_continuous`](../../LevyIntegration/Quadratic/Density.lean#L31) · [`Noise.GaussianWhite.upTo_product`](../../LevyIntegration/Quadratic/Density.lean#L54) · [`Noise.GaussianWhite.bracket_eq_setIntegral`](../../LevyIntegration/Quadratic/Density.lean#L63) · [`Noise.GaussianWhite.product_integrableOn`](../../LevyIntegration/Quadratic/Density.lean#L67) · [`Noise.GaussianWhite.bracket_density`](../../LevyIntegration/Quadratic/Density.lean#L77) · [`Noise.GaussianWhite.bracket_continuous`](../../LevyIntegration/Quadratic/Density.lean#L91) · [`Noise.GaussianWhite.IsProcess.window_gridVariation`](../../LevyIntegration/Quadratic/Density.lean#L97)
- **Definitions and types** · [`Noise.slab`](../../LevyIntegration/Quadratic/Density.lean#L18) · [`Noise.GaussianWhite.density`](../../LevyIntegration/Quadratic/Density.lean#L50)

## [Quadratic.FiniteVariation](../../LevyIntegration/Quadratic/FiniteVariation.lean)

Adding finite-variation terms to a continuous path.

- **Results** · [`Ito.qsum_add`](../../LevyIntegration/Quadratic/FiniteVariation.lean#L23) · [`Ito.GridBV.sub`](../../LevyIntegration/Quadratic/FiniteVariation.lean#L32) · [`Ito.GridBV.cross_zero`](../../LevyIntegration/Quadratic/FiniteVariation.lean#L42) · [`Ito.prefixError_add`](../../LevyIntegration/Quadratic/FiniteVariation.lean#L72) · [`Ito.GridBV.prefix_zero`](../../LevyIntegration/Quadratic/FiniteVariation.lean#L85) · [`Ito.cumulative_delta`](../../LevyIntegration/Quadratic/FiniteVariation.lean#L96) · [`Ito.cumulative_gridBV`](../../LevyIntegration/Quadratic/FiniteVariation.lean#L105) · [`Ito.cumulative_continuous`](../../LevyIntegration/Quadratic/FiniteVariation.lean#L123)
- **Definitions and types** · [`Ito.GridBV`](../../LevyIntegration/Quadratic/FiniteVariation.lean#L17) · [`Ito.crossSum`](../../LevyIntegration/Quadratic/FiniteVariation.lean#L20) · [`Ito.cumulative`](../../LevyIntegration/Quadratic/FiniteVariation.lean#L93)

## [Quadratic.Gaussian](../../LevyIntegration/Quadratic/Gaussian.lean)

Gaussian quadratic variation without spatial support or moment restrictions.

- **Results** · [`Noise.stopped_realPath_eq`](../../LevyIntegration/Quadratic/Gaussian.lean#L19) · [`Noise.GaussianWhite.IsProcess.gridVariation_square`](../../LevyIntegration/Quadratic/Gaussian.lean#L87) · [`Noise.GaussianWhite.IsProcess.gridVariation`](../../LevyIntegration/Quadratic/Gaussian.lean#L124)
- **Private proofs** · [`Noise.GaussianWhite.window_predictable`](../../LevyIntegration/Quadratic/Gaussian.lean#L36) · [`Noise.GaussianWhite.window_eventually`](../../LevyIntegration/Quadratic/Gaussian.lean#L41) · [`Noise.GaussianWhite.window_clock`](../../LevyIntegration/Quadratic/Gaussian.lean#L50) · [`Noise.GaussianWhite.window_error`](../../LevyIntegration/Quadratic/Gaussian.lean#L74)
- **Private definitions** · [`Noise.GaussianWhite.window`](../../LevyIntegration/Quadratic/Gaussian.lean#L33)

## [Quadratic.Integration](../../LevyIntegration/Quadratic/Integration.lean)

Multivariate Itô formula for mixed Lévy integrals.

- **Results** · [`Noise.MixedBasis.IsProcess.cadlag`](../../LevyIntegration/Quadratic/Integration.lean#L29) · [`Noise.MixedBasis.polarizedClock`](../../LevyIntegration/Quadratic/Integration.lean#L40) · [`Noise.MixedBasis.rawCovariation`](../../LevyIntegration/Quadratic/Integration.lean#L53) · [`Noise.MixedBasis.ito`](../../LevyIntegration/Quadratic/Integration.lean#L67)

## [Quadratic.Intervals](../../LevyIntegration/Quadratic/Intervals.lean)

From scalar variation at grid nodes to matrix variation on all grid intervals.

- **Results** · [`Ito.ContinuousBracket.interval`](../../LevyIntegration/Quadratic/Intervals.lean#L19) · [`Ito.taggedSum_crossSum`](../../LevyIntegration/Quadratic/Intervals.lean#L29) · [`Ito.PolarizedClock.bracketError_le`](../../LevyIntegration/Quadratic/Intervals.lean#L69)
- **Definitions and types** · [`Ito.PolarizedClock`](../../LevyIntegration/Quadratic/Intervals.lean#L50)
- **Private proofs** · [`Ito.crossSum_bound`](../../LevyIntegration/Quadratic/Intervals.lean#L57)

## [Quadratic.JumpSeries](../../LevyIntegration/Quadratic/JumpSeries.lean)

Polarization of the jump sums on all subintervals.

- **Results** · [`Noise.squareSlices`](../../LevyIntegration/Quadratic/JumpSeries.lean#L18) · [`Noise.jumpSquare_hasSum`](../../LevyIntegration/Quadratic/JumpSeries.lean#L39) · [`Noise.sliceValue_add_mark`](../../LevyIntegration/Quadratic/JumpSeries.lean#L51) · [`Noise.sliceValue_add`](../../LevyIntegration/Quadratic/JumpSeries.lean#L60) · [`Noise.jumpCross_hasSum`](../../LevyIntegration/Quadratic/JumpSeries.lean#L71) · [`Noise.MixedBasis.jumpCross_interval`](../../LevyIntegration/Quadratic/JumpSeries.lean#L92)
- **Definitions and types** · [`Noise.jumpCross`](../../LevyIntegration/Quadratic/JumpSeries.lean#L67)

## [Quadratic.Marked](../../LevyIntegration/Quadratic/Marked.lean)

Mean-square control of all grid increments of the omitted jumps.

- **Results** · [`Noise.RealPredictable.compensated_cutoff`](../../LevyIntegration/Quadratic/Marked.lean#L22) · [`Noise.RealPredictable.cutoff_martingale`](../../LevyIntegration/Quadratic/Marked.lean#L36) · [`Noise.RealPredictable.cutoff_error`](../../LevyIntegration/Quadratic/Marked.lean#L47) · [`Noise.RealPredictable.qsum_cutoff_error`](../../LevyIntegration/Quadratic/Marked.lean#L63)

## [Quadratic.Martingale](../../LevyIntegration/Quadratic/Martingale.lean)

A grid-independent error bound for square-integrable martingales.

- **Results** · [`Noise.martingale_increment_sq`](../../LevyIntegration/Quadratic/Martingale.lean#L22) · [`Noise.martingale_qsum`](../../LevyIntegration/Quadratic/Martingale.lean#L44) · [`Noise.martingale_qsum_bound`](../../LevyIntegration/Quadratic/Martingale.lean#L60) · [`Noise.qsum_small_martingale`](../../LevyIntegration/Quadratic/Martingale.lean#L87)

## [Quadratic.Matrix](../../LevyIntegration/Quadratic/Matrix.lean)

Continuous covariation matrix for a family of stochastic integrals.

- **Results** · [`Noise.GaussianWhite.continuousBracket_spec`](../../LevyIntegration/Quadratic/Matrix.lean#L35) · [`Noise.GaussianWhite.bracket_polarization`](../../LevyIntegration/Quadratic/Matrix.lean#L48) · [`Noise.MixedBasis.continuousBracket_spec`](../../LevyIntegration/Quadratic/Matrix.lean#L77) · [`Noise.MixedBasis.total_polarization`](../../LevyIntegration/Quadratic/Matrix.lean#L85)
- **Definitions and types** · [`Noise.GaussianWhite.continuousBracket`](../../LevyIntegration/Quadratic/Matrix.lean#L25) · [`Noise.MixedBasis.continuousBracket`](../../LevyIntegration/Quadratic/Matrix.lean#L74)

## [Quadratic.Mixed](../../LevyIntegration/Quadratic/Mixed.lean)

Quadratic variation of a scalar mixed integral.

- **Results** · [`Noise.MixedBasis.IsProcess.gridVariation`](../../LevyIntegration/Quadratic/Mixed.lean#L29)
- **Definitions and types** · [`Noise.MixedBasis.quadraticVariation`](../../LevyIntegration/Quadratic/Mixed.lean#L26)

## [Quadratic.Paths](../../LevyIntegration/Quadratic/Paths.lean)

Identifying jumps simultaneously at all times.

- **Results** · [`Noise.drift_continuous`](../../LevyIntegration/Quadratic/Paths.lean#L19) · [`Noise.large_cadlag`](../../LevyIntegration/Quadratic/Paths.lean#L27) · [`Noise.smallPart_right`](../../LevyIntegration/Quadratic/Paths.lean#L33) · [`Noise.stopped_eq_on`](../../LevyIntegration/Quadratic/Paths.lean#L72) · [`Noise.LocallyAdmissible.eventually_before`](../../LevyIntegration/Quadratic/Paths.lean#L79) · [`Noise.IsIntegralProcess.jumps`](../../LevyIntegration/Quadratic/Paths.lean#L89) · [`Noise.MixedBasis.IsProcess.jumps`](../../LevyIntegration/Quadratic/Paths.lean#L120)
- **Private proofs** · [`Noise.bounded_jumps`](../../LevyIntegration/Quadratic/Paths.lean#L40)

## [Quadratic.Poisson](../../LevyIntegration/Quadratic/Poisson.lean)

Itô formula for jump and drift integrals without Gaussian data.

- **Results** · [`Noise.IsIntegralProcess.add`](../../LevyIntegration/Quadratic/Poisson.lean#L19) · [`Noise.IsIntegralProcess.cadlag`](../../LevyIntegration/Quadratic/Poisson.lean#L28) · [`Noise.jumpVector_jumps`](../../LevyIntegration/Quadratic/Poisson.lean#L37) · [`Noise.jumpCross_interval`](../../LevyIntegration/Quadratic/Poisson.lean#L54) · [`Noise.rawCovariation`](../../LevyIntegration/Quadratic/Poisson.lean#L76) · [`Noise.jump_ito`](../../LevyIntegration/Quadratic/Poisson.lean#L97)
- **Definitions and types** · [`Noise.zeroBracket`](../../LevyIntegration/Quadratic/Poisson.lean#L71)

## [Quadratic.Polarization](../../LevyIntegration/Quadratic/Polarization.lean)

A finite family of scalar limits yields the raw matrix criterion.

- **Results** · [`Ito.rawCovariation_of_polarization`](../../LevyIntegration/Quadratic/Polarization.lean#L20)

## [Quadratic.Prefix](../../LevyIntegration/Quadratic/Prefix.lean)

Convergence of quadratic sums uniformly over grid prefixes.

- **Results** · [`Ito.qsum_nonneg`](../../LevyIntegration/Quadratic/Prefix.lean#L27) · [`Ito.qsum_mono`](../../LevyIntegration/Quadratic/Prefix.lean#L30) · [`Ito.norm_le_prefixError`](../../LevyIntegration/Quadratic/Prefix.lean#L41) · [`Ito.aemeasurable_sup_norm`](../../LevyIntegration/Quadratic/Prefix.lean#L47) · [`Ito.aemeasurable_prefixError`](../../LevyIntegration/Quadratic/Prefix.lean#L58) · [`Ito.prefixError_iff`](../../LevyIntegration/Quadratic/Prefix.lean#L68) · [`Ito.diagonal_zero`](../../LevyIntegration/Quadratic/Prefix.lean#L85)
- **Definitions and types** · [`Ito.delta`](../../LevyIntegration/Quadratic/Prefix.lean#L21) · [`Ito.qsum`](../../LevyIntegration/Quadratic/Prefix.lean#L24) · [`Ito.prefixError`](../../LevyIntegration/Quadratic/Prefix.lean#L34) · [`Ito.GridVariation`](../../LevyIntegration/Quadratic/Prefix.lean#L38)

## [Quadratic.Strips](../../LevyIntegration/Quadratic/Strips.lean)

Time strips through a finite spatial window.

- **Results** · [`Noise.GaussianWhite.IsProcess.clampSum`](../../LevyIntegration/Quadratic/Strips.lean#L87)
- **Definitions and types** · [`Noise.realPath`](../../LevyIntegration/Quadratic/Strips.lean#L24) · [`Noise.GaussianWhite.strips`](../../LevyIntegration/Quadratic/Strips.lean#L30)
- **Private proofs** · [`Noise.GaussianWhite.small_strips`](../../LevyIntegration/Quadratic/Strips.lean#L45) · [`Noise.GaussianWhite.strip_increment`](../../LevyIntegration/Quadratic/Strips.lean#L65)

## [Quadratic.Vector](../../LevyIntegration/Quadratic/Vector.lean)

Vector paths and their left limits.

- **Results** · [`Noise.toNNReal_left`](../../LevyIntegration/Quadratic/Vector.lean#L22) · [`Noise.vectorPath_cadlag`](../../LevyIntegration/Quadratic/Vector.lean#L28) · [`Noise.vectorPath_leftLim`](../../LevyIntegration/Quadratic/Vector.lean#L48) · [`Noise.MixedBasis.vectorPath_measurable`](../../LevyIntegration/Quadratic/Vector.lean#L59) · [`Noise.MixedBasis.vectorPath_jumps`](../../LevyIntegration/Quadratic/Vector.lean#L63)
- **Definitions and types** · [`Noise.vectorPath`](../../LevyIntegration/Quadratic/Vector.lean#L19)

## [Quadratic.White](../../LevyIntegration/Quadratic/White.lean)

Itô formula for white noise and for spatial convolution.

- **Results** · [`Noise.GaussianWhite.IsProcess.continuous`](../../LevyIntegration/Quadratic/White.lean#L24) · [`Noise.GaussianWhite.vectorPath_continuous`](../../LevyIntegration/Quadratic/White.lean#L35) · [`Noise.GaussianWhite.rawCovariation`](../../LevyIntegration/Quadratic/White.lean#L41) · [`Noise.GaussianWhite.ito`](../../LevyIntegration/Quadratic/White.lean#L71) · [`Noise.GaussianWhite.colored_ito`](../../LevyIntegration/Quadratic/White.lean#L87)

## [Quadratic](../../LevyIntegration/Quadratic.lean)

Collects the imports for this topic.
