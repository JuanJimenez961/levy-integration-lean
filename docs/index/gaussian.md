# Gaussian white noise and spatial coloring

[All topics](../../README.md#complete-declaration-index)

Names omit the leading `LevyIntegration.` namespace. Links open the declaration in its source file.

## [Color.Cauchy](../../LevyIntegration/Color/Cauchy.lean)

Cauchy control of transformed fields from original tests.

- **Results** · [`Noise.GaussianWhite.cap_congr`](../../LevyIntegration/Color/Cauchy.lean#L24) · [`Noise.GaussianWhite.cap_color_error`](../../LevyIntegration/Color/Cauchy.lean#L35) · [`Noise.GaussianWhite.colored_mean_zero_iff`](../../LevyIntegration/Color/Cauchy.lean#L46) · [`Noise.GaussianWhite.cap_color_cauchy`](../../LevyIntegration/Color/Cauchy.lean#L56) · [`Noise.GaussianWhite.cap_color_transfer`](../../LevyIntegration/Color/Cauchy.lean#L68)

## [Color.Comparison](../../LevyIntegration/Color/Comparison.lean)

Separating jump and colored Gaussian approximation errors.

- **Results** · [`Noise.GaussianWhite.colored_mean_tendsto_iff`](../../LevyIntegration/Color/Comparison.lean#L24) · [`Noise.GaussianWhite.colored_mean_dominated`](../../LevyIntegration/Color/Comparison.lean#L45) · [`Noise.GaussianWhite.colored_approximation_iff`](../../LevyIntegration/Color/Comparison.lean#L59) · [`Noise.GaussianWhite.jump_admissible_of_integrable`](../../LevyIntegration/Color/Comparison.lean#L68) · [`Noise.GaussianWhite.color_finite_of_integrable`](../../LevyIntegration/Color/Comparison.lean#L75) · [`Noise.GaussianWhite.colored_integrable_of_absolute`](../../LevyIntegration/Color/Comparison.lean#L84) · [`Noise.GaussianWhite.colored_integrable_iff`](../../LevyIntegration/Color/Comparison.lean#L94)

## [Color.Complete](../../LevyIntegration/Color/Complete.lean)

Completion in probability for the pathwise L² norm.

- **Results** · [`Noise.GaussianWhite.cap_limit_unique`](../../LevyIntegration/Color/Complete.lean#L23) · [`Noise.GaussianWhite.cap_limit_finite`](../../LevyIntegration/Color/Complete.lean#L33) · [`Noise.GaussianWhite.cap_complete`](../../LevyIntegration/Color/Complete.lean#L51) · [`Noise.GaussianWhite.capEnergy_complete`](../../LevyIntegration/Color/Complete.lean#L66)

## [Color.Continuity](../../LevyIntegration/Color/Continuity.lean)

Order continuity before spatial convolution, including signed kernels.

- **Results** · [`Noise.GaussianWhite.colored_order_continuous`](../../LevyIntegration/Color/Continuity.lean#L22) · [`Noise.GaussianWhite.pure_integrable_iff_tested`](../../LevyIntegration/Color/Continuity.lean#L29) · [`Noise.GaussianWhite.tested_dominated`](../../LevyIntegration/Color/Continuity.lean#L35) · [`Noise.GaussianWhite.tested_mono_field`](../../LevyIntegration/Color/Continuity.lean#L44) · [`Noise.GaussianWhite.tested_criterion`](../../LevyIntegration/Color/Continuity.lean#L52)

## [Color.Distance](../../LevyIntegration/Color/Distance.lean)

Estimates and uniqueness for limits in capped space-time energy.

- **Results** · [`Noise.GaussianWhite.cap_sub_comm`](../../LevyIntegration/Color/Distance.lean#L24) · [`Noise.GaussianWhite.pathEnergy_triangle`](../../LevyIntegration/Color/Distance.lean#L29) · [`Noise.GaussianWhite.cap_triangle_le`](../../LevyIntegration/Color/Distance.lean#L49) · [`Noise.GaussianWhite.cap_sub_triangle`](../../LevyIntegration/Color/Distance.lean#L56) · [`Noise.GaussianWhite.cap_fatou`](../../LevyIntegration/Color/Distance.lean#L61) · [`Noise.GaussianWhite.cap_zero_ae`](../../LevyIntegration/Color/Distance.lean#L76)
- **Private proofs** · [`Noise.GaussianWhite.capped_triangle`](../../LevyIntegration/Color/Distance.lean#L37)

## [Color.Dominated](../../LevyIntegration/Color/Dominated.lean)

Dominated convergence for the absolute convolution and its squared energy.

- **Results** · [`Noise.GaussianWhite.absoluteColor_dominated`](../../LevyIntegration/Color/Dominated.lean#L24) · [`Noise.GaussianWhite.absoluteEnergy_dominated`](../../LevyIntegration/Color/Dominated.lean#L39) · [`Noise.GaussianWhite.capAbsolute_dominated`](../../LevyIntegration/Color/Dominated.lean#L54) · [`Noise.GaussianWhite.testedEnergy_dominated`](../../LevyIntegration/Color/Dominated.lean#L68) · [`Noise.GaussianWhite.tested_eq_absolute`](../../LevyIntegration/Color/Dominated.lean#L76)

## [Color.Domination](../../LevyIntegration/Color/Domination.lean)

Pathwise domination on the signed original-field domain.

- **Results** · [`Noise.GaussianWhite.colored_local`](../../LevyIntegration/Color/Domination.lean#L22) · [`Noise.GaussianWhite.tested_eventually_zero`](../../LevyIntegration/Color/Domination.lean#L36) · [`Noise.GaussianWhite.tested_of_pathDominated`](../../LevyIntegration/Color/Domination.lean#L62) · [`Noise.GaussianWhite.colored_of_pathDominated`](../../LevyIntegration/Color/Domination.lean#L69)

## [Color.Envelope](../../LevyIntegration/Color/Envelope.lean)

Domination before spatial convolution.

- **Results** · [`Noise.GaussianWhite.measurable_absoluteColor`](../../LevyIntegration/Color/Envelope.lean#L41) · [`Noise.GaussianWhite.measurable_absoluteEnergy`](../../LevyIntegration/Color/Envelope.lean#L49) · [`Noise.GaussianWhite.absoluteColor_mono`](../../LevyIntegration/Color/Envelope.lean#L54) · [`Noise.GaussianWhite.absoluteEnergy_mono`](../../LevyIntegration/Color/Envelope.lean#L60) · [`Noise.GaussianWhite.color_le_absolute`](../../LevyIntegration/Color/Envelope.lean#L65) · [`Noise.GaussianWhite.energy_le_absolute`](../../LevyIntegration/Color/Envelope.lean#L71) · [`Noise.GaussianWhite.integrable_at_iff`](../../LevyIntegration/Color/Envelope.lean#L75) · [`Noise.GaussianWhite.ae_absoluteColor`](../../LevyIntegration/Color/Envelope.lean#L83) · [`Noise.GaussianWhite.convolvable_of_absolute`](../../LevyIntegration/Color/Envelope.lean#L91) · [`Noise.GaussianWhite.absoluteColor_add_le`](../../LevyIntegration/Color/Envelope.lean#L102) · [`Noise.GaussianWhite.absoluteEnergy_add_le`](../../LevyIntegration/Color/Envelope.lean#L112) · [`Noise.GaussianWhite.absoluteEnergy_sub_ne_top`](../../LevyIntegration/Color/Envelope.lean#L126)
- **Definitions and types** · [`Noise.GaussianWhite.absoluteColor`](../../LevyIntegration/Color/Envelope.lean#L31) · [`Noise.GaussianWhite.absoluteEnergy`](../../LevyIntegration/Color/Envelope.lean#L35) · [`Noise.GaussianWhite.capAbsolute`](../../LevyIntegration/Color/Envelope.lean#L38)

## [Color.Exponential](../../LevyIntegration/Color/Exponential.lean)

The signed stochastic exponential in the original colored domain.

- **Results** · [`Noise.lag_dominated`](../../LevyIntegration/Color/Exponential.lean#L27) · [`Noise.GaussianWhite.LocalColorLimit.lag_mul`](../../LevyIntegration/Color/Exponential.lean#L43) · [`Noise.GaussianWhite.LocalColorLimit.solves_iff`](../../LevyIntegration/Color/Exponential.lean#L49) · [`Noise.GaussianWhite.exists_unique_original_doleansDade`](../../LevyIntegration/Color/Exponential.lean#L71)

## [Color.Extension](../../LevyIntegration/Color/Extension.lean)

Identification of the original-field Daniell extension.

- **Results** · [`Noise.GaussianWhite.PairIntegral.tendsto_of_cap_errors`](../../LevyIntegration/Color/Extension.lean#L21) · [`Noise.GaussianWhite.PairIntegral.tendsto_colored`](../../LevyIntegration/Color/Extension.lean#L36) · [`Noise.GaussianWhite.PairIntegral.extension_colored`](../../LevyIntegration/Color/Extension.lean#L49) · [`Noise.GaussianWhite.colored_extension_iff`](../../LevyIntegration/Color/Extension.lean#L60) · [`Noise.GaussianWhite.colored_extension_of_absolute`](../../LevyIntegration/Color/Extension.lean#L70) · [`Noise.GaussianWhite.colored_extension_iff_of_nonneg`](../../LevyIntegration/Color/Extension.lean#L80) · [`Noise.GaussianWhite.colored_original_criterion`](../../LevyIntegration/Color/Extension.lean#L90) · [`Noise.GaussianWhite.pair_pure_iff`](../../LevyIntegration/Color/Extension.lean#L100) · [`Noise.GaussianWhite.pure_colored_original_criterion`](../../LevyIntegration/Color/Extension.lean#L108) · [`Noise.GaussianWhite.pure_colored_original_iff`](../../LevyIntegration/Color/Extension.lean#L114)

## [Color.Extraction](../../LevyIntegration/Color/Extraction.lean)

Completeness of predictable fields in probability for the spatial L² norm.

- **Results** · [`Noise.GaussianWhite.pointwise_subsequence`](../../LevyIntegration/Color/Extraction.lean#L101)
- **Private proofs** · [`Noise.GaussianWhite.geometric_eventually`](../../LevyIntegration/Color/Extraction.lean#L32) · [`Noise.GaussianWhite.ratio_pos`](../../LevyIntegration/Color/Extraction.lean#L54) · [`Noise.GaussianWhite.ratio_le`](../../LevyIntegration/Color/Extraction.lean#L57) · [`Noise.GaussianWhite.threshold_pos`](../../LevyIntegration/Color/Extraction.lean#L60) · [`Noise.GaussianWhite.threshold_le`](../../LevyIntegration/Color/Extraction.lean#L63) · [`Noise.GaussianWhite.pointwise_of_geometric`](../../LevyIntegration/Color/Extraction.lean#L66)
- **Private definitions** · [`Noise.GaussianWhite.ratio`](../../LevyIntegration/Color/Extraction.lean#L30) · [`Noise.GaussianWhite.threshold`](../../LevyIntegration/Color/Extraction.lean#L52)

## [Color.Gluing](../../LevyIntegration/Color/Gluing.lean)

A predictable completed transform on the whole half-line.

- **Results** · [`Noise.GaussianWhite.exists_localColorLimit`](../../LevyIntegration/Color/Gluing.lean#L41) · [`Noise.GaussianWhite.LocalColorLimit.unique`](../../LevyIntegration/Color/Gluing.lean#L51) · [`Noise.GaussianWhite.convolvable_upTo`](../../LevyIntegration/Color/Gluing.lean#L61) · [`Noise.GaussianWhite.localColorLimit_of_convolvable`](../../LevyIntegration/Color/Gluing.lean#L68) · [`Noise.GaussianWhite.localColorLimit_of_nonneg`](../../LevyIntegration/Color/Gluing.lean#L75)
- **Private proofs** · [`Noise.GaussianWhite.glue_restrictions`](../../LevyIntegration/Color/Gluing.lean#L21)

## [Color.Identification](../../LevyIntegration/Color/Identification.lean)

Original-field Daniell integrals via completed spatial coloring.

- **Results** · [`Noise.GaussianWhite.PairIntegral.extension_colorLimit`](../../LevyIntegration/Color/Identification.lean#L21) · [`Noise.GaussianWhite.ColorLimit.extension_iff`](../../LevyIntegration/Color/Identification.lean#L35) · [`Noise.GaussianWhite.signed_completed_iff`](../../LevyIntegration/Color/Identification.lean#L45) · [`Noise.GaussianWhite.pure_completed_iff`](../../LevyIntegration/Color/Identification.lean#L54)

## [Color.Ito](../../LevyIntegration/Color/Ito.lean)

Itô's formula with an original-field colored Daniell gradient integral.

- **Results** · [`Noise.GaussianWhite.original_gradient_domain`](../../LevyIntegration/Color/Ito.lean#L25) · [`Noise.GaussianWhite.original_ito_process`](../../LevyIntegration/Color/Ito.lean#L40) · [`Noise.GaussianWhite.original_ito_of_fields`](../../LevyIntegration/Color/Ito.lean#L60)

## [Color.Kernel](../../LevyIntegration/Color/Kernel.lean)

Integrable kernels act on simple predictable tests.

- **Results** · [`Noise.GaussianWhite.absoluteColor_bound`](../../LevyIntegration/Color/Kernel.lean#L22) · [`Noise.GaussianWhite.absoluteColor_mass`](../../LevyIntegration/Color/Kernel.lean#L29) · [`Noise.GaussianWhite.simple_bound`](../../LevyIntegration/Color/Kernel.lean#L52) · [`Noise.GaussianWhite.simple_convolvable_at`](../../LevyIntegration/Color/Kernel.lean#L59) · [`Noise.GaussianWhite.simple_convolvable`](../../LevyIntegration/Color/Kernel.lean#L67) · [`Noise.GaussianWhite.simple_absolute_bound`](../../LevyIntegration/Color/Kernel.lean#L70) · [`Noise.GaussianWhite.simple_color_finite`](../../LevyIntegration/Color/Kernel.lean#L96) · [`Noise.GaussianWhite.absoluteColor_eq_of_nonneg`](../../LevyIntegration/Color/Kernel.lean#L103) · [`Noise.GaussianWhite.absoluteEnergy_eq_of_nonneg`](../../LevyIntegration/Color/Kernel.lean#L116)

## [Color.Laws](../../LevyIntegration/Color/Laws.lean)

The signed original-field rule satisfies the stochastic calculus laws.

- **Results** · [`Noise.GaussianWhite.colored_laws`](../../LevyIntegration/Color/Laws.lean#L22)

## [Color.Mean](../../LevyIntegration/Color/Mean.lean)

Two-sided comparison of the original-field mean.

- **Results** · [`Noise.GaussianWhite.cap_le_tested`](../../LevyIntegration/Color/Mean.lean#L32) · [`Noise.GaussianWhite.tested_le_absolute`](../../LevyIntegration/Color/Mean.lean#L36) · [`Noise.GaussianWhite.tested_le_mean`](../../LevyIntegration/Color/Mean.lean#L41) · [`Noise.GaussianWhite.energyBound_mono`](../../LevyIntegration/Color/Mean.lean#L50) · [`Noise.GaussianWhite.energyBound_tendsto`](../../LevyIntegration/Color/Mean.lean#L53) · [`Noise.GaussianWhite.PairIntegral.cap_bound`](../../LevyIntegration/Color/Mean.lean#L60) · [`Noise.GaussianWhite.colored_mean_le`](../../LevyIntegration/Color/Mean.lean#L70) · [`Noise.GaussianWhite.jump_mean_le_colored`](../../LevyIntegration/Color/Mean.lean#L81)
- **Definitions and types** · [`Noise.GaussianWhite.testedEnergy`](../../LevyIntegration/Color/Mean.lean#L29) · [`Noise.GaussianWhite.energyBound`](../../LevyIntegration/Color/Mean.lean#L48)

## [Color.Necessity](../../LevyIntegration/Color/Necessity.lean)

Necessity of the absolute energy test for nonnegative coloring kernels.

- **Results** · [`Noise.GaussianWhite.absoluteColor_fatou`](../../LevyIntegration/Color/Necessity.lean#L28) · [`Noise.GaussianWhite.absoluteEnergy_fatou`](../../LevyIntegration/Color/Necessity.lean#L38) · [`Noise.GaussianWhite.capAbsolute_fatou`](../../LevyIntegration/Color/Necessity.lean#L49) · [`Noise.GaussianWhite.cap_absolute_le_mean`](../../LevyIntegration/Color/Necessity.lean#L58) · [`Noise.GaussianWhite.infinite_absolute_le_capped`](../../LevyIntegration/Color/Necessity.lean#L67) · [`Noise.GaussianWhite.finite_absolute_of_integrable`](../../LevyIntegration/Color/Necessity.lean#L87)

## [Color.Process](../../LevyIntegration/Color/Process.lean)

Original-field colored integrals as càdlàg processes.

- **Results** · [`Noise.GaussianWhite.LocalColorLimit.process_iff`](../../LevyIntegration/Color/Process.lean#L27) · [`Noise.GaussianWhite.original_process_iff`](../../LevyIntegration/Color/Process.lean#L40) · [`Noise.GaussianWhite.original_process_finite`](../../LevyIntegration/Color/Process.lean#L51) · [`Noise.GaussianWhite.original_process_criterion`](../../LevyIntegration/Color/Process.lean#L57) · [`Noise.GaussianWhite.original_adapted`](../../LevyIntegration/Color/Process.lean#L67) · [`Noise.GaussianWhite.colored_regular`](../../LevyIntegration/Color/Process.lean#L72) · [`Noise.GaussianWhite.original_cadlag`](../../LevyIntegration/Color/Process.lean#L77) · [`Noise.GaussianWhite.original_stopped`](../../LevyIntegration/Color/Process.lean#L83) · [`Noise.GaussianWhite.pure_original_process_criterion`](../../LevyIntegration/Color/Process.lean#L90)

## [Color.Product](../../LevyIntegration/Color/Product.lean)

Time-dependent predictable multipliers commute with completed coloring.

- **Results** · [`Noise.GaussianWhite.TimeField.color_mul`](../../LevyIntegration/Color/Product.lean#L29) · [`Noise.GaussianWhite.cap_of_approx`](../../LevyIntegration/Color/Product.lean#L47) · [`Noise.GaussianWhite.ColorLimit.pointwise`](../../LevyIntegration/Color/Product.lean#L61) · [`Noise.GaussianWhite.ColorLimit.mul_of_tested`](../../LevyIntegration/Color/Product.lean#L87) · [`Noise.GaussianWhite.ColorLimit.mul`](../../LevyIntegration/Color/Product.lean#L112)
- **Definitions and types** · [`Noise.GaussianWhite.TimeField`](../../LevyIntegration/Color/Product.lean#L25)
- **Private proofs** · [`Noise.GaussianWhite.simple_time_mul`](../../LevyIntegration/Color/Product.lean#L35)

## [Color.Realization](../../LevyIntegration/Color/Realization.lean)

Spatial coloring by completion.

- **Results** · [`Noise.GaussianWhite.exists_colorLimit`](../../LevyIntegration/Color/Realization.lean#L39) · [`Noise.GaussianWhite.ColorLimit.unique`](../../LevyIntegration/Color/Realization.lean#L48) · [`Noise.GaussianWhite.ColorLimit.congr`](../../LevyIntegration/Color/Realization.lean#L54) · [`Noise.GaussianWhite.colorLimit_of_convolvable`](../../LevyIntegration/Color/Realization.lean#L67) · [`Noise.GaussianWhite.ColorLimit.eq_color`](../../LevyIntegration/Color/Realization.lean#L84)
- **Definitions and types** · [`Noise.GaussianWhite.ColorLimit`](../../LevyIntegration/Color/Realization.lean#L30)

## [Color.Restriction](../../LevyIntegration/Color/Restriction.lean)

Restriction of the completed transform to time intervals.

- **Results** · [`Noise.GaussianWhite.upTo_nested`](../../LevyIntegration/Color/Restriction.lean#L24) · [`Noise.GaussianWhite.upTo_mul_right`](../../LevyIntegration/Color/Restriction.lean#L34) · [`Noise.GaussianWhite.stopAt_mul_one`](../../LevyIntegration/Color/Restriction.lean#L39) · [`Noise.GaussianWhite.upTo_mul_one`](../../LevyIntegration/Color/Restriction.lean#L46) · [`Noise.GaussianWhite.ColorLimit.upTo`](../../LevyIntegration/Color/Restriction.lean#L49) · [`Noise.GaussianWhite.ColorLimit.stopAt`](../../LevyIntegration/Color/Restriction.lean#L59) · [`Noise.GaussianWhite.LocalColorLimit.tested`](../../LevyIntegration/Color/Restriction.lean#L79) · [`Noise.GaussianWhite.LocalColorLimit.finite`](../../LevyIntegration/Color/Restriction.lean#L82) · [`Noise.GaussianWhite.LocalColorLimit.mul`](../../LevyIntegration/Color/Restriction.lean#L85) · [`Noise.GaussianWhite.LocalColorLimit.stopAt`](../../LevyIntegration/Color/Restriction.lean#L93)
- **Definitions and types** · [`Noise.GaussianWhite.LocallyTested`](../../LevyIntegration/Color/Restriction.lean#L70) · [`Noise.GaussianWhite.LocalColorLimit`](../../LevyIntegration/Color/Restriction.lean#L74)

## [Color.Rule](../../LevyIntegration/Color/Rule.lean)

The original-field Daniell rule for spatially colored Gaussian noise.

- **Results** · [`Noise.GaussianWhite.simple_color_energy`](../../LevyIntegration/Color/Rule.lean#L28) · [`Noise.GaussianWhite.PairIntegral.colored_sub`](../../LevyIntegration/Color/Rule.lean#L33) · [`Noise.GaussianWhite.PairProcess.colored_value`](../../LevyIntegration/Color/Rule.lean#L53) · [`Noise.GaussianWhite.simple_cap_color_le_mean`](../../LevyIntegration/Color/Rule.lean#L60) · [`Noise.GaussianWhite.simple_cap_absolute_le_mean`](../../LevyIntegration/Color/Rule.lean#L73)
- **Definitions and types** · [`Noise.GaussianWhite.coloredRule`](../../LevyIntegration/Color/Rule.lean#L43)

## [Color.Scalar](../../LevyIntegration/Color/Scalar.lean)

A small-scalar energy test for signed spatial convolution.

- **Results** · [`Noise.GaussianWhite.tested_scaling_iff`](../../LevyIntegration/Color/Scalar.lean#L25) · [`Noise.GaussianWhite.signed_scaling_criterion`](../../LevyIntegration/Color/Scalar.lean#L44)

## [Color.Sign](../../LevyIntegration/Color/Sign.lean)

Quadratic bounds from the Daniell mean of the original tests.

- **Results** · [`Noise.SimpleRule.value_sum`](../../LevyIntegration/Color/Sign.lean#L29) · [`Noise.SimpleRule.sign_estimate`](../../LevyIntegration/Color/Sign.lean#L39) · [`Noise.SimpleRule.qsum_bound`](../../LevyIntegration/Color/Sign.lean#L72) · [`Noise.SimpleRule.variation_bound_of_qsum`](../../LevyIntegration/Color/Sign.lean#L98) · [`Noise.SimpleRule.variation_bound`](../../LevyIntegration/Color/Sign.lean#L119)

## [Color.Signed](../../LevyIntegration/Color/Signed.lean)

An exact approximation criterion for signed integrable kernels.

- **Results** · [`Noise.Predictable.closer`](../../LevyIntegration/Color/Signed.lean#L27) · [`Noise.GaussianWhite.tested_mono`](../../LevyIntegration/Color/Signed.lean#L67) · [`Noise.GaussianWhite.colored_integrable_iff_tested`](../../LevyIntegration/Color/Signed.lean#L72) · [`Noise.GaussianWhite.signed_original_criterion`](../../LevyIntegration/Color/Signed.lean#L101) · [`Noise.GaussianWhite.signed_original_iff`](../../LevyIntegration/Color/Signed.lean#L108) · [`Noise.GaussianWhite.tested_integrable_iff_absolute`](../../LevyIntegration/Color/Signed.lean#L115)
- **Definitions and types** · [`Noise.GaussianWhite.TestedIntegrable`](../../LevyIntegration/Color/Signed.lean#L63)

## [Color.Tails](../../LevyIntegration/Color/Tails.lean)

A uniform energy criterion for signed Gaussian coloring.

- **Results** · [`Noise.GaussianWhite.pathEnergy_smul`](../../LevyIntegration/Color/Tails.lean#L23) · [`Noise.GaussianWhite.bounded_test_energy_iff`](../../LevyIntegration/Color/Tails.lean#L36) · [`Noise.GaussianWhite.signed_energy_criterion`](../../LevyIntegration/Color/Tails.lean#L72)
- **Definitions and types** · [`Noise.GaussianWhite.BoundedTestEnergy`](../../LevyIntegration/Color/Tails.lean#L29)

## [Color.Tested](../../LevyIntegration/Color/Tested.lean)

Testing a possibly signed kernel on the convolution domain.

- **Results** · [`Noise.GaussianWhite.cap_color_le_tested`](../../LevyIntegration/Color/Tested.lean#L22) · [`Noise.GaussianWhite.infinite_color_le_tested`](../../LevyIntegration/Color/Tested.lean#L55)

## [Color.Variation](../../LevyIntegration/Color/Variation.lean)

Separating the continuous contribution by time partitions.

- **Results** · [`Noise.GaussianWhite.PairProcess.cap_restricted`](../../LevyIntegration/Color/Variation.lean#L27) · [`Noise.GaussianWhite.capEnergy_le_of_upTo`](../../LevyIntegration/Color/Variation.lean#L42) · [`Noise.GaussianWhite.PairProcess.cap_le_mean`](../../LevyIntegration/Color/Variation.lean#L66)
- **Definitions and types** · [`Noise.GaussianWhite.capEnergy`](../../LevyIntegration/Color/Variation.lean#L24)

## [Color](../../LevyIntegration/Color.lean)

Daniell integration with domination before spatial coloring.


## [Gaussian.Agreement](../../LevyIntegration/Gaussian/Agreement.lean)

Sharp energy stopping and agreement on individual paths.

- **Results** · [`Noise.GaussianWhite.mass_through_le`](../../LevyIntegration/Gaussian/Agreement.lean#L24) · [`Noise.GaussianWhite.pathEnergy_stopped_le`](../../LevyIntegration/Gaussian/Agreement.lean#L52) · [`Noise.GaussianWhite.stopped_square`](../../LevyIntegration/Gaussian/Agreement.lean#L68) · [`Noise.GaussianWhite.pathEnergy_ne_top_iff`](../../LevyIntegration/Gaussian/Agreement.lean#L74) · [`Noise.GaussianWhite.Integral.congr`](../../LevyIntegration/Gaussian/Agreement.lean#L84) · [`Noise.GaussianWhite.integral_zero`](../../LevyIntegration/Gaussian/Agreement.lean#L88) · [`Noise.GaussianWhite.Integral.add`](../../LevyIntegration/Gaussian/Agreement.lean#L93) · [`Noise.GaussianWhite.Integral.zero_on`](../../LevyIntegration/Gaussian/Agreement.lean#L97) · [`Noise.GaussianWhite.Integral.locality`](../../LevyIntegration/Gaussian/Agreement.lean#L115) · [`Noise.GaussianWhite.LocalIntegral.congr`](../../LevyIntegration/Gaussian/Agreement.lean#L125) · [`Noise.GaussianWhite.exists_local`](../../LevyIntegration/Gaussian/Agreement.lean#L131) · [`Noise.GaussianWhite.LocalIntegral.locality`](../../LevyIntegration/Gaussian/Agreement.lean#L138)

## [Gaussian.Carrier](../../LevyIntegration/Gaussian/Carrier.lean)

Filtered spaces with zero jump data and the predictable event rule.

- **Results** · [`Noise.GaussianWhite.Integral.pullout`](../../LevyIntegration/Gaussian/Carrier.lean#L47)
- **Definitions and types** · [`Noise.noJumps`](../../LevyIntegration/Gaussian/Carrier.lean#L18)

## [Gaussian.CellBound](../../LevyIntegration/Gaussian/CellBound.lean)

Recovery of path energy from the simple Gaussian Daniell mean.

- **Results** · [`Noise.GaussianWhite.pathEnergy_le_mean`](../../LevyIntegration/Gaussian/CellBound.lean#L103)
- **Private proofs** · [`Noise.GaussianWhite.capped_integral_compare`](../../LevyIntegration/Gaussian/CellBound.lean#L24) · [`Noise.GaussianWhite.measurable_cell_value`](../../LevyIntegration/Gaussian/CellBound.lean#L46) · [`Noise.GaussianWhite.cap_bound_of_limit`](../../LevyIntegration/Gaussian/CellBound.lean#L53)

## [Gaussian.CellCovariation](../../LevyIntegration/Gaussian/CellCovariation.lean)

L¹ convergence of the quadratic covariation on finite windows.

- **Results** · [`Noise.GaussianWhite.cell_covariation_L1`](../../LevyIntegration/Gaussian/CellCovariation.lean#L75) · [`Noise.GaussianWhite.cell_covariation_inMeasure`](../../LevyIntegration/Gaussian/CellCovariation.lean#L116)
- **Private proofs** · [`Noise.GaussianWhite.l1_of_setIntegrals`](../../LevyIntegration/Gaussian/CellCovariation.lean#L22) · [`Noise.GaussianWhite.covariance_on_event`](../../LevyIntegration/Gaussian/CellCovariation.lean#L42) · [`Noise.GaussianWhite.covariation_integrable`](../../LevyIntegration/Gaussian/CellCovariation.lean#L63)

## [Gaussian.CellDeterministic](../../LevyIntegration/Gaussian/CellDeterministic.lean)

Fourth moments and deterministic cell products.

- **Results** · [`Noise.GaussianWhite.Integral.cell_product_limit`](../../LevyIntegration/Gaussian/CellDeterministic.lean#L216)
- **Private proofs** · [`Noise.GaussianWhite.fourth_nonneg`](../../LevyIntegration/Gaussian/CellDeterministic.lean#L25) · [`Noise.GaussianWhite.fourth_gaussian`](../../LevyIntegration/Gaussian/CellDeterministic.lean#L27) · [`Noise.GaussianWhite.dev_le`](../../LevyIntegration/Gaussian/CellDeterministic.lean#L52) · [`Noise.GaussianWhite.sq_bound`](../../LevyIntegration/Gaussian/CellDeterministic.lean#L63) · [`Noise.GaussianWhite.dev_product`](../../LevyIntegration/Gaussian/CellDeterministic.lean#L115) · [`Noise.GaussianWhite.cell_mean`](../../LevyIntegration/Gaussian/CellDeterministic.lean#L142) · [`Noise.GaussianWhite.product_bound`](../../LevyIntegration/Gaussian/CellDeterministic.lean#L177)
- **Private definitions** · [`Noise.GaussianWhite.fourth`](../../LevyIntegration/Gaussian/CellDeterministic.lean#L23)

## [Gaussian.CellFubini](../../LevyIntegration/Gaussian/CellFubini.lean)

Path energy as a product-space integral on events.

- **Results** · [`Noise.GaussianWhite.pathEnergy_integral`](../../LevyIntegration/Gaussian/CellFubini.lean#L17)

## [Gaussian.CellLimit](../../LevyIntegration/Gaussian/CellLimit.lean)

Convergence of cell products tested against varying events.

- **Results** · [`Noise.GaussianWhite.Cell.limit`](../../LevyIntegration/Gaussian/CellLimit.lean#L115) · [`Noise.GaussianWhite.cell_limit`](../../LevyIntegration/Gaussian/CellLimit.lean#L133)
- **Private proofs** · [`Noise.GaussianWhite.Cell.rect_piece`](../../LevyIntegration/Gaussian/CellLimit.lean#L29) · [`Noise.GaussianWhite.Cell.rect_inner`](../../LevyIntegration/Gaussian/CellLimit.lean#L56) · [`Noise.GaussianWhite.Cell.rect_limit`](../../LevyIntegration/Gaussian/CellLimit.lean#L78)

## [Gaussian.CellLocal](../../LevyIntegration/Gaussian/CellLocal.lean)

Local quadratic covariation in probability.

- **Results** · [`Noise.GaussianWhite.LocalIntegral.stopped_eq`](../../LevyIntegration/Gaussian/CellLocal.lean#L26) · [`Noise.GaussianWhite.cell_local_covariation_inMeasure`](../../LevyIntegration/Gaussian/CellLocal.lean#L72) · [`Noise.GaussianWhite.exists_local_cell`](../../LevyIntegration/Gaussian/CellLocal.lean#L117) · [`Noise.GaussianWhite.cell_quadratic_variation_L1`](../../LevyIntegration/Gaussian/CellLocal.lean#L135) · [`Noise.GaussianWhite.cell_local_quadratic_variation_inMeasure`](../../LevyIntegration/Gaussian/CellLocal.lean#L148)
- **Private proofs** · [`Noise.GaussianWhite.stopped_cells`](../../LevyIntegration/Gaussian/CellLocal.lean#L44) · [`Noise.GaussianWhite.diagonal_covariation`](../../LevyIntegration/Gaussian/CellLocal.lean#L128)

## [Gaussian.CellOperator](../../LevyIntegration/Gaussian/CellOperator.lean)

Restriction operators on cells and uniform bounds on the covariance error.

- **Results** · [`Noise.GaussianWhite.Cell.restrict_apply`](../../LevyIntegration/Gaussian/CellOperator.lean#L28) · [`Noise.GaussianWhite.Cell.sq_norm`](../../LevyIntegration/Gaussian/CellOperator.lean#L32) · [`Noise.GaussianWhite.Cell.restrict_sum_sq`](../../LevyIntegration/Gaussian/CellOperator.lean#L37) · [`Noise.GaussianWhite.Cell.masked_inner`](../../LevyIntegration/Gaussian/CellOperator.lean#L68) · [`Noise.GaussianWhite.Cell.err_symm`](../../LevyIntegration/Gaussian/CellOperator.lean#L90) · [`Noise.GaussianWhite.Cell.err_add`](../../LevyIntegration/Gaussian/CellOperator.lean#L99) · [`Noise.GaussianWhite.Cell.err_smul`](../../LevyIntegration/Gaussian/CellOperator.lean#L104) · [`Noise.GaussianWhite.Cell.err_bound`](../../LevyIntegration/Gaussian/CellOperator.lean#L108) · [`Noise.GaussianWhite.Cell.Rect.supported`](../../LevyIntegration/Gaussian/CellOperator.lean#L128) · [`Noise.GaussianWhite.Cell.dense_err`](../../LevyIntegration/Gaussian/CellOperator.lean#L136)
- **Definitions and types** · [`Noise.GaussianWhite.Cell.restrict`](../../LevyIntegration/Gaussian/CellOperator.lean#L20) · [`Noise.GaussianWhite.Cell.err`](../../LevyIntegration/Gaussian/CellOperator.lean#L63) · [`Noise.GaussianWhite.Cell.Rect`](../../LevyIntegration/Gaussian/CellOperator.lean#L120) · [`Noise.GaussianWhite.Cell.Supported`](../../LevyIntegration/Gaussian/CellOperator.lean#L125)
- **Private proofs** · [`Noise.GaussianWhite.Cell.masked_bound`](../../LevyIntegration/Gaussian/CellOperator.lean#L77)

## [Gaussian.CellRare](../../LevyIntegration/Gaussian/CellRare.lean)

Negligible Gaussian energy on rare events depending on each cell.

- **Results** · [`Noise.GaussianWhite.cell_rare_limit_of_finite_energy`](../../LevyIntegration/Gaussian/CellRare.lean#L199) · [`Noise.GaussianWhite.cell_rare_limit`](../../LevyIntegration/Gaussian/CellRare.lean#L233)
- **Private proofs** · [`Noise.GaussianWhite.Cell.square_event`](../../LevyIntegration/Gaussian/CellRare.lean#L27) · [`Noise.GaussianWhite.Cell.gaussian_event`](../../LevyIntegration/Gaussian/CellRare.lean#L46) · [`Noise.GaussianWhite.Cell.norm_mask_sq`](../../LevyIntegration/Gaussian/CellRare.lean#L65) · [`Noise.GaussianWhite.Cell.mass_nonneg`](../../LevyIntegration/Gaussian/CellRare.lean#L78) · [`Noise.GaussianWhite.Cell.mass_le`](../../LevyIntegration/Gaussian/CellRare.lean#L81) · [`Noise.GaussianWhite.Cell.mass_add`](../../LevyIntegration/Gaussian/CellRare.lean#L91) · [`Noise.GaussianWhite.Cell.mass_smul`](../../LevyIntegration/Gaussian/CellRare.lean#L99) · [`Noise.GaussianWhite.Cell.rect_mass`](../../LevyIntegration/Gaussian/CellRare.lean#L103) · [`Noise.GaussianWhite.Cell.dense_mass`](../../LevyIntegration/Gaussian/CellRare.lean#L140)
- **Private definitions** · [`Noise.GaussianWhite.Cell.mass`](../../LevyIntegration/Gaussian/CellRare.lean#L75)

## [Gaussian.CellSign](../../LevyIntegration/Gaussian/CellSign.lean)

Bound on cell squares using signed simple tests.

- **Results** · [`Noise.GaussianWhite.simple_pathEnergy_ne_top`](../../LevyIntegration/Gaussian/CellSign.lean#L25) · [`Noise.GaussianWhite.pathEnergy_infinite_sub_simple`](../../LevyIntegration/Gaussian/CellSign.lean#L38) · [`Noise.GaussianWhite.cell_mean_le`](../../LevyIntegration/Gaussian/CellSign.lean#L106)
- **Private proofs** · [`Noise.GaussianWhite.sign_estimate`](../../LevyIntegration/Gaussian/CellSign.lean#L50) · [`Noise.GaussianWhite.cap_squares`](../../LevyIntegration/Gaussian/CellSign.lean#L70) · [`Noise.GaussianWhite.sign_cap_bound`](../../LevyIntegration/Gaussian/CellSign.lean#L80)

## [Gaussian.Closed](../../LevyIntegration/Gaussian/Closed.lean)

Closure of continuous versions under local Daniell approximation.

- **Results** · [`Noise.GaussianWhite.upTo_sub`](../../LevyIntegration/Gaussian/Closed.lean#L35) · [`Noise.GaussianWhite.stopAt_sub`](../../LevyIntegration/Gaussian/Closed.lean#L42) · [`Noise.GaussianWhite.continuous_of_limit`](../../LevyIntegration/Gaussian/Closed.lean#L83)
- **Private proofs** · [`Noise.GaussianWhite.cap_triangle`](../../LevyIntegration/Gaussian/Closed.lean#L23) · [`Noise.GaussianWhite.comparison`](../../LevyIntegration/Gaussian/Closed.lean#L48)

## [Gaussian.Complete](../../LevyIntegration/Gaussian/Complete.lean)

Existence of the Daniell extension for any simple integral rule.

- **Results** · [`Noise.SimpleRule.DaniellIntegrable.exists_extension`](../../LevyIntegration/Gaussian/Complete.lean#L24) · [`Noise.SimpleRule.daniell_integrable_iff`](../../LevyIntegration/Gaussian/Complete.lean#L52)

## [Gaussian.Construction.Density](../../LevyIntegration/Gaussian/Construction/Density.lean)

Density of predictable rectangles in the space-time L² domain.

- **Results** · [`Noise.GaussianConstruction.predictable_density`](../../LevyIntegration/Gaussian/Construction/Density.lean#L109)
- **Definitions and types** · [`Noise.GaussianConstruction.SpaceL2`](../../LevyIntegration/Gaussian/Construction/Density.lean#L24)
- **Private proofs** · [`Noise.GaussianConstruction.pred_le`](../../LevyIntegration/Gaussian/Construction/Density.lean#L30) · [`Noise.GaussianConstruction.pred_ae`](../../LevyIntegration/Gaussian/Construction/Density.lean#L36) · [`Noise.GaussianConstruction.extend_zero`](../../LevyIntegration/Gaussian/Construction/Density.lean#L49) · [`Noise.GaussianConstruction.orthogonal_of_sets`](../../LevyIntegration/Gaussian/Construction/Density.lean#L72) · [`Noise.GaussianConstruction.window_zero`](../../LevyIntegration/Gaussian/Construction/Density.lean#L85)
- **Private definitions** · [`Noise.GaussianConstruction.lift`](../../LevyIntegration/Gaussian/Construction/Density.lean#L26) · [`Noise.GaussianConstruction.pred`](../../LevyIntegration/Gaussian/Construction/Density.lean#L28)

## [Gaussian.Construction.Deterministic](../../LevyIntegration/Gaussian/Construction/Deterministic.lean)

Construction of the predictable isometry from elementary tests.

- **Results** · [`Noise.GaussianData.gram`](../../LevyIntegration/Gaussian/Construction/Deterministic.lean#L69) · [`Noise.GaussianData.on_window`](../../LevyIntegration/Gaussian/Construction/Deterministic.lean#L88) · [`Noise.GaussianData.graph_le`](../../LevyIntegration/Gaussian/Construction/Deterministic.lean#L116) · [`Noise.GaussianData.exists_isometry`](../../LevyIntegration/Gaussian/Construction/Deterministic.lean#L124)
- **Definitions and types** · [`Noise.GaussianData`](../../LevyIntegration/Gaussian/Construction/Deterministic.lean#L26) · [`Noise.GaussianData.elementary`](../../LevyIntegration/Gaussian/Construction/Deterministic.lean#L47)
- **Private proofs** · [`Noise.GaussianData.intersect_inner`](../../LevyIntegration/Gaussian/Construction/Deterministic.lean#L54)

## [Gaussian.Construction.Graph](../../LevyIntegration/Gaussian/Construction/Graph.lean)

Isometric extension by closing the graph of elementary values.

- **Results** · [`Noise.GaussianConstruction.graph_mem`](../../LevyIntegration/Gaussian/Construction/Graph.lean#L25) · [`Noise.GaussianConstruction.graph_induction`](../../LevyIntegration/Gaussian/Construction/Graph.lean#L28) · [`Noise.GaussianConstruction.Matches.norm`](../../LevyIntegration/Gaussian/Construction/Graph.lean#L39) · [`Noise.GaussianConstruction.Matches.unique`](../../LevyIntegration/Gaussian/Construction/Graph.lean#L59) · [`Noise.GaussianConstruction.Matches.closed`](../../LevyIntegration/Gaussian/Construction/Graph.lean#L66) · [`Noise.GaussianConstruction.Matches.extend`](../../LevyIntegration/Gaussian/Construction/Graph.lean#L88)
- **Definitions and types** · [`Noise.GaussianConstruction.graph`](../../LevyIntegration/Gaussian/Construction/Graph.lean#L23) · [`Noise.GaussianConstruction.Matches`](../../LevyIntegration/Gaussian/Construction/Graph.lean#L36) · [`Noise.GaussianConstruction.domain`](../../LevyIntegration/Gaussian/Construction/Graph.lean#L64)

## [Gaussian.Construction](../../LevyIntegration/Gaussian/Construction.lean)

Adaptedness, event restrictions and agreement with deterministic tests.

- **Results** · [`Noise.GaussianData.mask_apply`](../../LevyIntegration/Gaussian/Construction.lean#L46) · [`Noise.GaussianData.mean_zero`](../../LevyIntegration/Gaussian/Construction.lean#L54) · [`Noise.GaussianData.past_meas`](../../LevyIntegration/Gaussian/Construction.lean#L77) · [`Noise.GaussianData.event_graph`](../../LevyIntegration/Gaussian/Construction.lean#L110) · [`Noise.GaussianData.ito_mem`](../../LevyIntegration/Gaussian/Construction.lean#L150) · [`Noise.GaussianData.ito_window`](../../LevyIntegration/Gaussian/Construction.lean#L153) · [`Noise.GaussianData.det_mem`](../../LevyIntegration/Gaussian/Construction.lean#L159) · [`Noise.GaussianData.ito_deterministic`](../../LevyIntegration/Gaussian/Construction.lean#L166)
- **Definitions and types** · [`Noise.GaussianData.mask`](../../LevyIntegration/Gaussian/Construction.lean#L20) · [`Noise.GaussianData.ito`](../../LevyIntegration/Gaussian/Construction.lean#L148) · [`Noise.GaussianData.toGaussianWhite`](../../LevyIntegration/Gaussian/Construction.lean#L177)

## [Gaussian.Continuous](../../LevyIntegration/Gaussian/Continuous.lean)

Continuous Gaussian integrals on the full local energy domain.

- **Results** · [`Noise.GaussianWhite.mean_dominated_ae`](../../LevyIntegration/Gaussian/Continuous.lean#L29) · [`Noise.GaussianWhite.continuous_ae`](../../LevyIntegration/Gaussian/Continuous.lean#L117)
- **Private proofs** · [`Noise.GaussianWhite.continuous_window`](../../LevyIntegration/Gaussian/Continuous.lean#L73)
- **Private definitions** · [`Noise.GaussianWhite.continuousSpace`](../../LevyIntegration/Gaussian/Continuous.lean#L57)

## [Gaussian.Daniell](../../LevyIntegration/Gaussian/Daniell.lean)

Simple integral rules, outer means, extension uniqueness and Lévy compatibility.

- **Results** · [`Noise.SimpleRule.mean_mono`](../../LevyIntegration/Gaussian/Daniell.lean#L44) · [`Noise.SimpleRule.outerMean_eq`](../../LevyIntegration/Gaussian/Daniell.lean#L50) · [`Noise.SimpleRule.Extension.integrable`](../../LevyIntegration/Gaussian/Daniell.lean#L68) · [`Noise.SimpleRule.test_limit`](../../LevyIntegration/Gaussian/Daniell.lean#L73) · [`Noise.SimpleRule.test_difference`](../../LevyIntegration/Gaussian/Daniell.lean#L85) · [`Noise.SimpleRule.Extension.tendsto`](../../LevyIntegration/Gaussian/Daniell.lean#L109) · [`Noise.SimpleRule.Extension.unique`](../../LevyIntegration/Gaussian/Daniell.lean#L119) · [`Noise.levyRule_mean`](../../LevyIntegration/Gaussian/Daniell.lean#L133) · [`Noise.levyRule_extension`](../../LevyIntegration/Gaussian/Daniell.lean#L136)
- **Definitions and types** · [`Noise.SimpleRule`](../../LevyIntegration/Gaussian/Daniell.lean#L25) · [`Noise.SimpleRule.mean`](../../LevyIntegration/Gaussian/Daniell.lean#L37) · [`Noise.SimpleRule.outerMean`](../../LevyIntegration/Gaussian/Daniell.lean#L41) · [`Noise.SimpleRule.DaniellIntegrable`](../../LevyIntegration/Gaussian/Daniell.lean#L59) · [`Noise.SimpleRule.Extension`](../../LevyIntegration/Gaussian/Daniell.lean#L63) · [`Noise.levyRule`](../../LevyIntegration/Gaussian/Daniell.lean#L126)

## [Gaussian.EnergyMean](../../LevyIntegration/Gaussian/EnergyMean.lean)

Upper bound for the Gaussian mean by expected capped energy.

- **Results** · [`Noise.GaussianWhite.pathEnergy_mono`](../../LevyIntegration/Gaussian/EnergyMean.lean#L23) · [`Noise.GaussianWhite.mean_le_capped_pathEnergy`](../../LevyIntegration/Gaussian/EnergyMean.lean#L71) · [`Noise.GaussianWhite.mean_tendsto_of_capped_pathEnergy`](../../LevyIntegration/Gaussian/EnergyMean.lean#L92)
- **Private proofs** · [`Noise.GaussianWhite.stopped_pathEnergy_le`](../../LevyIntegration/Gaussian/EnergyMean.lean#L29) · [`Noise.GaussianWhite.stopped_norm_le`](../../LevyIntegration/Gaussian/EnergyMean.lean#L57)

## [Gaussian.Extension](../../LevyIntegration/Gaussian/Extension.lean)

Daniell identification, covariance and Gaussian laws on deterministic tests.

- **Results** · [`Noise.GaussianWhite.extension_iff`](../../LevyIntegration/Gaussian/Extension.lean#L48) · [`Noise.GaussianWhite.Integral.covariance`](../../LevyIntegration/Gaussian/Extension.lean#L67) · [`Noise.GaussianWhite.colored_iff`](../../LevyIntegration/Gaussian/Extension.lean#L81) · [`Noise.GaussianWhite.exists_colored`](../../LevyIntegration/Gaussian/Extension.lean#L86) · [`Noise.GaussianWhite.ColoredIntegral.unique`](../../LevyIntegration/Gaussian/Extension.lean#L91) · [`Noise.GaussianWhite.ColoredIntegral.covariance`](../../LevyIntegration/Gaussian/Extension.lean#L95) · [`Noise.GaussianWhite.ColoredIntegral.gaussian`](../../LevyIntegration/Gaussian/Extension.lean#L100)
- **Definitions and types** · [`Noise.GaussianWhite.ColoredIntegral`](../../LevyIntegration/Gaussian/Extension.lean#L78)
- **Private proofs** · [`Noise.GaussianWhite.simple_limit`](../../LevyIntegration/Gaussian/Extension.lean#L19)

## [Gaussian.GridContinuity](../../LevyIntegration/Gaussian/GridContinuity.lean)

Continuous modification from a fourth-moment tail estimate.

- **Results** · [`GridContinuity.exists_continuous`](../../LevyIntegration/Gaussian/GridContinuity.lean#L179)
- **Private proofs** · [`GridContinuity.idx_lt`](../../LevyIntegration/Gaussian/GridContinuity.lean#L29) · [`GridContinuity.loc`](../../LevyIntegration/Gaussian/GridContinuity.lean#L35) · [`GridContinuity.refine_idx`](../../LevyIntegration/Gaussian/GridContinuity.lean#L44) · [`GridContinuity.near_idx`](../../LevyIntegration/Gaussian/GridContinuity.lean#L58) · [`GridContinuity.node_step`](../../LevyIntegration/Gaussian/GridContinuity.lean#L71) · [`GridContinuity.node_gap`](../../LevyIntegration/Gaussian/GridContinuity.lean#L79) · [`GridContinuity.bc`](../../LevyIntegration/Gaussian/GridContinuity.lean#L89) · [`GridContinuity.good_ae`](../../LevyIntegration/Gaussian/GridContinuity.lean#L104) · [`GridContinuity.adjacent`](../../LevyIntegration/Gaussian/GridContinuity.lean#L133) · [`GridContinuity.continuous_limit`](../../LevyIntegration/Gaussian/GridContinuity.lean#L143)
- **Private definitions** · [`GridContinuity.node`](../../LevyIntegration/Gaussian/GridContinuity.lean#L25) · [`GridContinuity.idx`](../../LevyIntegration/Gaussian/GridContinuity.lean#L27) · [`GridContinuity.Good`](../../LevyIntegration/Gaussian/GridContinuity.lean#L100) · [`GridContinuity.limit`](../../LevyIntegration/Gaussian/GridContinuity.lean#L129)

## [Gaussian.Isonormal](../../LevyIntegration/Gaussian/Isonormal.lean)

Filtered isonormal process and conditional second moments.

- **Results** · [`Noise.Isonormal.eval_eq`](../../LevyIntegration/Gaussian/Isonormal.lean#L42) · [`Noise.Isonormal.eval_add`](../../LevyIntegration/Gaussian/Isonormal.lean#L45) · [`Noise.Isonormal.eval_law`](../../LevyIntegration/Gaussian/Isonormal.lean#L49) · [`Noise.Isonormal.eval_mean`](../../LevyIntegration/Gaussian/Isonormal.lean#L56) · [`Noise.Isonormal.eval_sq`](../../LevyIntegration/Gaussian/Isonormal.lean#L62) · [`Noise.Isonormal.eval_past`](../../LevyIntegration/Gaussian/Isonormal.lean#L71) · [`Noise.Isonormal.eval_independent`](../../LevyIntegration/Gaussian/Isonormal.lean#L76) · [`Noise.Isonormal.mixed`](../../LevyIntegration/Gaussian/Isonormal.lean#L159) · [`Noise.Isonormal.centered`](../../LevyIntegration/Gaussian/Isonormal.lean#L198) · [`Noise.Isonormal.integral_deterministic`](../../LevyIntegration/Gaussian/Isonormal.lean#L225)
- **Definitions and types** · [`Noise.Isonormal`](../../LevyIntegration/Gaussian/Isonormal.lean#L25) · [`Noise.Isonormal.eval`](../../LevyIntegration/Gaussian/Isonormal.lean#L39) · [`Noise.Isonormal.data`](../../LevyIntegration/Gaussian/Isonormal.lean#L205) · [`Noise.Isonormal.toGaussianWhite`](../../LevyIntegration/Gaussian/Isonormal.lean#L223)
- **Private proofs** · [`Noise.Isonormal.factor`](../../LevyIntegration/Gaussian/Isonormal.lean#L85) · [`Noise.Isonormal.on_event`](../../LevyIntegration/Gaussian/Isonormal.lean#L96) · [`Noise.Isonormal.polarize`](../../LevyIntegration/Gaussian/Isonormal.lean#L111) · [`Noise.Isonormal.future_mixed`](../../LevyIntegration/Gaussian/Isonormal.lean#L122) · [`Noise.Isonormal.past_future`](../../LevyIntegration/Gaussian/Isonormal.lean#L144)

## [Gaussian.Local](../../LevyIntegration/Gaussian/Local.lean)

Daniell existence for fields of almost surely finite energy.

- **Results** · [`Noise.GaussianWhite.mean_le_stopped`](../../LevyIntegration/Gaussian/Local.lean#L25) · [`Noise.GaussianWhite.local_mean_limit`](../../LevyIntegration/Gaussian/Local.lean#L63) · [`Noise.GaussianWhite.local_approximation`](../../LevyIntegration/Gaussian/Local.lean#L108) · [`Noise.GaussianWhite.extension_of_finite_pathEnergy`](../../LevyIntegration/Gaussian/Local.lean#L157) · [`Noise.GaussianWhite.colored_extension_of_finite_pathEnergy`](../../LevyIntegration/Gaussian/Local.lean#L168)

## [Gaussian.LocalAlgebra](../../LevyIntegration/Gaussian/LocalAlgebra.lean)

Algebra and dominated convergence at almost surely finite energy.

- **Results** · [`Noise.GaussianWhite.LocalIntegral.aemeasurable`](../../LevyIntegration/Gaussian/LocalAlgebra.lean#L19) · [`Noise.GaussianWhite.local_of_eventually`](../../LevyIntegration/Gaussian/LocalAlgebra.lean#L25) · [`Noise.GaussianWhite.LocalIntegral.approx`](../../LevyIntegration/Gaussian/LocalAlgebra.lean#L35) · [`Noise.GaussianWhite.LocalIntegral.sub`](../../LevyIntegration/Gaussian/LocalAlgebra.lean#L47) · [`Noise.GaussianWhite.LocalIntegral.add`](../../LevyIntegration/Gaussian/LocalAlgebra.lean#L61) · [`Noise.GaussianWhite.LocalIntegral.smul`](../../LevyIntegration/Gaussian/LocalAlgebra.lean#L65) · [`Noise.GaussianWhite.LocalIntegral.finset_sum`](../../LevyIntegration/Gaussian/LocalAlgebra.lean#L77) · [`Noise.GaussianWhite.LocalIntegral.mean_bound`](../../LevyIntegration/Gaussian/LocalAlgebra.lean#L88) · [`Noise.GaussianWhite.LocalIntegral.tendsto_of_mean`](../../LevyIntegration/Gaussian/LocalAlgebra.lean#L112) · [`Noise.GaussianWhite.LocalIntegral.tendsto_of_dominated`](../../LevyIntegration/Gaussian/LocalAlgebra.lean#L123) · [`Noise.GaussianWhite.LocalIntegral.countably_additive`](../../LevyIntegration/Gaussian/LocalAlgebra.lean#L134)

## [Gaussian.LocalClock](../../LevyIntegration/Gaussian/LocalClock.lean)

Stopping by predictable accumulated energy.

- **Results** · [`Noise.GaussianWhite.measurable_pathEnergy`](../../LevyIntegration/Gaussian/LocalClock.lean#L32) · [`Noise.GaussianWhite.predictable_stopRegion`](../../LevyIntegration/Gaussian/LocalClock.lean#L41) · [`Noise.GaussianWhite.mem_stopRegion`](../../LevyIntegration/Gaussian/LocalClock.lean#L56) · [`Noise.GaussianWhite.stopped_energy`](../../LevyIntegration/Gaussian/LocalClock.lean#L60) · [`Noise.GaussianWhite.measurable_excess`](../../LevyIntegration/Gaussian/LocalClock.lean#L89) · [`Noise.GaussianWhite.predictable_afterExcess`](../../LevyIntegration/Gaussian/LocalClock.lean#L97) · [`Noise.GaussianWhite.stopRegion_compl`](../../LevyIntegration/Gaussian/LocalClock.lean#L105)
- **Definitions and types** · [`Noise.GaussianWhite.energyDensity`](../../LevyIntegration/Gaussian/LocalClock.lean#L24) · [`Noise.GaussianWhite.pathEnergy`](../../LevyIntegration/Gaussian/LocalClock.lean#L26) · [`Noise.GaussianWhite.stopRegion`](../../LevyIntegration/Gaussian/LocalClock.lean#L29) · [`Noise.GaussianWhite.excess`](../../LevyIntegration/Gaussian/LocalClock.lean#L86) · [`Noise.GaussianWhite.afterExcess`](../../LevyIntegration/Gaussian/LocalClock.lean#L94)
- **Private proofs** · [`Noise.GaussianWhite.density_eq`](../../LevyIntegration/Gaussian/LocalClock.lean#L36)

## [Gaussian.LocalValues](../../LevyIntegration/Gaussian/LocalValues.lean)

Identification of white and colored values by stopped integrals.

- **Results** · [`Noise.GaussianWhite.LocalIntegral.unique`](../../LevyIntegration/Gaussian/LocalValues.lean#L29) · [`Noise.GaussianWhite.LocalIntegral.stabilizes`](../../LevyIntegration/Gaussian/LocalValues.lean#L39) · [`Noise.GaussianWhite.Integral.localIntegral`](../../LevyIntegration/Gaussian/LocalValues.lean#L47) · [`Noise.GaussianWhite.local_of_extension`](../../LevyIntegration/Gaussian/LocalValues.lean#L51) · [`Noise.GaussianWhite.LocalIntegral.extension`](../../LevyIntegration/Gaussian/LocalValues.lean#L87) · [`Noise.GaussianWhite.extension_iff_local`](../../LevyIntegration/Gaussian/LocalValues.lean#L93) · [`Noise.GaussianWhite.exists_local_colored`](../../LevyIntegration/Gaussian/LocalValues.lean#L108) · [`Noise.GaussianWhite.LocalColoredIntegral.unique`](../../LevyIntegration/Gaussian/LocalValues.lean#L115) · [`Noise.GaussianWhite.LocalColoredIntegral.extension`](../../LevyIntegration/Gaussian/LocalValues.lean#L118) · [`Noise.GaussianWhite.ColoredIntegral.localColoredIntegral`](../../LevyIntegration/Gaussian/LocalValues.lean#L121) · [`Noise.GaussianWhite.LocalColoredIntegral.coloredIntegral`](../../LevyIntegration/Gaussian/LocalValues.lean#L125)
- **Definitions and types** · [`Noise.GaussianWhite.LocalIntegral`](../../LevyIntegration/Gaussian/LocalValues.lean#L23) · [`Noise.GaussianWhite.LocalColoredIntegral`](../../LevyIntegration/Gaussian/LocalValues.lean#L101)

## [Gaussian.Locality](../../LevyIntegration/Gaussian/Locality.lean)

Restriction of Gaussian integrals on events determined by the past.

- **Results** · [`Noise.GaussianWhite.Integral.energy`](../../LevyIntegration/Gaussian/Locality.lean#L21) · [`Noise.GaussianWhite.indicator_energy`](../../LevyIntegration/Gaussian/Locality.lean#L26) · [`Noise.GaussianWhite.dominated_norm`](../../LevyIntegration/Gaussian/Locality.lean#L31) · [`Noise.GaussianWhite.dominated_probability`](../../LevyIntegration/Gaussian/Locality.lean#L58) · [`Noise.GaussianWhite.Integral.stopped_eq`](../../LevyIntegration/Gaussian/Locality.lean#L96)
- **Private proofs** · [`Noise.GaussianWhite.agree_step`](../../LevyIntegration/Gaussian/Locality.lean#L70)

## [Gaussian.Localization](../../LevyIntegration/Gaussian/Localization.lean)

Gaussian localization by the energy clock.

- **Results** · [`Noise.GaussianWhite.past_energy`](../../LevyIntegration/Gaussian/Localization.lean#L24) · [`Noise.GaussianWhite.energy_adapted`](../../LevyIntegration/Gaussian/Localization.lean#L30) · [`Noise.GaussianWhite.energy_localizing`](../../LevyIntegration/Gaussian/Localization.lean#L35) · [`Noise.GaussianWhite.stopAt_square`](../../LevyIntegration/Gaussian/Localization.lean#L42) · [`Noise.GaussianWhite.IsProcess.indicator_stopped`](../../LevyIntegration/Gaussian/Localization.lean#L56) · [`Noise.GaussianWhite.IsProcess.locally_square_martingale`](../../LevyIntegration/Gaussian/Localization.lean#L71) · [`Noise.GaussianWhite.IsProcess.local_martingale`](../../LevyIntegration/Gaussian/Localization.lean#L80) · [`Noise.GaussianWhite.bracket_stopped`](../../LevyIntegration/Gaussian/Localization.lean#L86) · [`Noise.GaussianWhite.bracket_zero`](../../LevyIntegration/Gaussian/Localization.lean#L92) · [`Noise.GaussianWhite.IsProcess.product_local_martingale`](../../LevyIntegration/Gaussian/Localization.lean#L97)

## [Gaussian.Martingale](../../LevyIntegration/Gaussian/Martingale.lean)

Gaussian martingales and their integrated covariances.

- **Results** · [`Noise.GaussianWhite.IsProcess.integral`](../../LevyIntegration/Gaussian/Martingale.lean#L24) · [`Noise.GaussianWhite.IsProcess.masked_increment`](../../LevyIntegration/Gaussian/Martingale.lean#L28) · [`Noise.GaussianWhite.IsProcess.martingale`](../../LevyIntegration/Gaussian/Martingale.lean#L44) · [`Noise.GaussianWhite.bracket_adapted`](../../LevyIntegration/Gaussian/Martingale.lean#L62) · [`Noise.GaussianWhite.bracket_integrable`](../../LevyIntegration/Gaussian/Martingale.lean#L70) · [`Noise.GaussianWhite.IsProcess.setIntegral_product`](../../LevyIntegration/Gaussian/Martingale.lean#L89) · [`Noise.GaussianWhite.IsProcess.product_martingale`](../../LevyIntegration/Gaussian/Martingale.lean#L127) · [`Noise.GaussianWhite.IsProcess.square_martingale`](../../LevyIntegration/Gaussian/Martingale.lean#L145)
- **Definitions and types** · [`Noise.GaussianWhite.bracket`](../../LevyIntegration/Gaussian/Martingale.lean#L59)
- **Private proofs** · [`Noise.GaussianWhite.setIntegral_bracket`](../../LevyIntegration/Gaussian/Martingale.lean#L76)

## [Gaussian.Maximal](../../LevyIntegration/Gaussian/Maximal.lean)

Maximal estimates using the Daniell mean.

- **Results** · [`Noise.upTo_stopAt_le`](../../LevyIntegration/Gaussian/Maximal.lean#L22) · [`Noise.maximal_of_capped`](../../LevyIntegration/Gaussian/Maximal.lean#L30) · [`Noise.IsIntegralProcess.maximal`](../../LevyIntegration/Gaussian/Maximal.lean#L51) · [`Noise.GaussianWhite.IsProcess.maximal`](../../LevyIntegration/Gaussian/Maximal.lean#L64) · [`Noise.GaussianWhite.IsProcess.ucp`](../../LevyIntegration/Gaussian/Maximal.lean#L72)

## [Gaussian.Mixed](../../LevyIntegration/Gaussian/Mixed.lean)

A joint Daniell rule for a jump basis and scaled Gaussian noise.

- **Results** · [`Noise.GaussianWhite.mixed_mean_le`](../../LevyIntegration/Gaussian/Mixed.lean#L64) · [`Noise.GaussianWhite.mixed_extension`](../../LevyIntegration/Gaussian/Mixed.lean#L102) · [`Noise.GaussianWhite.mixed_extension_iff`](../../LevyIntegration/Gaussian/Mixed.lean#L131) · [`Noise.GaussianWhite.exists_mixed`](../../LevyIntegration/Gaussian/Mixed.lean#L142) · [`Noise.GaussianWhite.mixed_zero_value`](../../LevyIntegration/Gaussian/Mixed.lean#L149) · [`Noise.GaussianWhite.mixed_zero_mean`](../../LevyIntegration/Gaussian/Mixed.lean#L159) · [`Noise.GaussianWhite.mixed_zero_extension`](../../LevyIntegration/Gaussian/Mixed.lean#L166) · [`Noise.GaussianWhite.exists_mixed_scaled`](../../LevyIntegration/Gaussian/Mixed.lean#L182)
- **Definitions and types** · [`Noise.GaussianWhite.mixedRule`](../../LevyIntegration/Gaussian/Mixed.lean#L25)
- **Private proofs** · [`Noise.GaussianWhite.cap_bound`](../../LevyIntegration/Gaussian/Mixed.lean#L51) · [`Noise.GaussianWhite.probability_sum`](../../LevyIntegration/Gaussian/Mixed.lean#L84)

## [Gaussian.MixedAdditive](../../LevyIntegration/Gaussian/MixedAdditive.lean)

Countable additivity of the mixed rule in probability.

- **Results** · [`Noise.GaussianWhite.Integral.finset_sum`](../../LevyIntegration/Gaussian/MixedAdditive.lean#L23) · [`Noise.GaussianWhite.Integral.countably_additive`](../../LevyIntegration/Gaussian/MixedAdditive.lean#L35) · [`Noise.GaussianWhite.mixed_region_additive`](../../LevyIntegration/Gaussian/MixedAdditive.lean#L45) · [`Noise.GaussianWhite.mixed_countably_additive`](../../LevyIntegration/Gaussian/MixedAdditive.lean#L62)

## [Gaussian.MixedCriterion](../../LevyIntegration/Gaussian/MixedCriterion.lean)

Necessity and sufficiency of the combined characteristic condition.

- **Results** · [`Noise.GaussianWhite.capped_energy_le_mixed`](../../LevyIntegration/Gaussian/MixedCriterion.lean#L57) · [`Noise.GaussianWhite.mixed_components`](../../LevyIntegration/Gaussian/MixedCriterion.lean#L67) · [`Noise.GaussianWhite.mixed_daniell_integrable_iff`](../../LevyIntegration/Gaussian/MixedCriterion.lean#L82) · [`Noise.GaussianWhite.mixed_daniell_criterion`](../../LevyIntegration/Gaussian/MixedCriterion.lean#L106) · [`Noise.MixedBasis.daniell_criterion`](../../LevyIntegration/Gaussian/MixedCriterion.lean#L115)
- **Private proofs** · [`Noise.GaussianWhite.energy_at_cutoff`](../../LevyIntegration/Gaussian/MixedCriterion.lean#L32)

## [Gaussian.MixedLaw](../../LevyIntegration/Gaussian/MixedLaw.lean)

Characteristic exponent and independent scattering for the coupled basis.

- **Results** · [`Noise.MixedBasis.exists_value`](../../LevyIntegration/Gaussian/MixedLaw.lean#L74) · [`Noise.MixedBasis.Value.unique`](../../LevyIntegration/Gaussian/MixedLaw.lean#L79) · [`Noise.MixedBasis.Value.charFun`](../../LevyIntegration/Gaussian/MixedLaw.lean#L82) · [`Noise.MixedBasis.Value.iIndepFun`](../../LevyIntegration/Gaussian/MixedLaw.lean#L145) · [`Noise.MixedBasis.Value.countably_additive`](../../LevyIntegration/Gaussian/MixedLaw.lean#L152) · [`Noise.MixedBasis.exists_extension`](../../LevyIntegration/Gaussian/MixedLaw.lean#L159)
- **Definitions and types** · [`Noise.MixedBasis`](../../LevyIntegration/Gaussian/MixedLaw.lean#L25) · [`Noise.Isonormal.toMixedBasis`](../../LevyIntegration/Gaussian/MixedLaw.lean#L36) · [`Noise.MixedBasis.rule`](../../LevyIntegration/Gaussian/MixedLaw.lean#L57) · [`Noise.MixedBasis.Value`](../../LevyIntegration/Gaussian/MixedLaw.lean#L59) · [`Noise.MixedBasis.exponent`](../../LevyIntegration/Gaussian/MixedLaw.lean#L62)
- **Private proofs** · [`Noise.MixedBasis.indicator_simple`](../../LevyIntegration/Gaussian/MixedLaw.lean#L65) · [`Noise.MixedBasis.independent_finite`](../../LevyIntegration/Gaussian/MixedLaw.lean#L102)

## [Gaussian.MixedReverse](../../LevyIntegration/Gaussian/MixedReverse.lean)

Recovery of jump admissibility from the two means.

- **Results** · [`Noise.GaussianWhite.levy_mean_le_mixed`](../../LevyIntegration/Gaussian/MixedReverse.lean#L24) · [`Noise.GaussianWhite.admissible_of_mixed`](../../LevyIntegration/Gaussian/MixedReverse.lean#L47)

## [Gaussian.MixedSign](../../LevyIntegration/Gaussian/MixedSign.lean)

Control of cell squares for the mixed rule.

- **Results** · [`Noise.GaussianWhite.mixed_cell_mean_le`](../../LevyIntegration/Gaussian/MixedSign.lean#L25) · [`Noise.GaussianWhite.pathEnergy_le_of_cells`](../../LevyIntegration/Gaussian/MixedSign.lean#L55)

## [Gaussian.Necessity](../../LevyIntegration/Gaussian/Necessity.lean)

Exact white and colored criteria, including approximation in mean alone.

- **Results** · [`Noise.GaussianWhite.capped_energy_transfer`](../../LevyIntegration/Gaussian/Necessity.lean#L22) · [`Noise.GaussianWhite.capped_pathEnergy_le_mean`](../../LevyIntegration/Gaussian/Necessity.lean#L43) · [`Noise.GaussianWhite.infinite_energy_le_capped`](../../LevyIntegration/Gaussian/Necessity.lean#L47) · [`Noise.GaussianWhite.finite_pathEnergy_of_approximation`](../../LevyIntegration/Gaussian/Necessity.lean#L57) · [`Noise.GaussianWhite.finite_pathEnergy_of_integrable`](../../LevyIntegration/Gaussian/Necessity.lean#L64) · [`Noise.GaussianWhite.finite_pathEnergy_of_extension`](../../LevyIntegration/Gaussian/Necessity.lean#L74) · [`Noise.GaussianWhite.daniell_integrable_iff`](../../LevyIntegration/Gaussian/Necessity.lean#L78) · [`Noise.GaussianWhite.daniell_criterion`](../../LevyIntegration/Gaussian/Necessity.lean#L85) · [`Noise.GaussianWhite.daniell_iff_local`](../../LevyIntegration/Gaussian/Necessity.lean#L89) · [`Noise.GaussianWhite.colored_extension_iff_local`](../../LevyIntegration/Gaussian/Necessity.lean#L94) · [`Noise.GaussianWhite.colored_daniell_criterion`](../../LevyIntegration/Gaussian/Necessity.lean#L101)

## [Gaussian.Process](../../LevyIntegration/Gaussian/Process.lean)

Time restrictions and stopping of the Gaussian Daniell integral.

- **Results** · [`Noise.GaussianWhite.IsProcess.finite`](../../LevyIntegration/Gaussian/Process.lean#L30) · [`Noise.GaussianWhite.exists_process`](../../LevyIntegration/Gaussian/Process.lean#L33) · [`Noise.GaussianWhite.IsProcess.unique`](../../LevyIntegration/Gaussian/Process.lean#L38) · [`Noise.GaussianWhite.IsProcess.congr`](../../LevyIntegration/Gaussian/Process.lean#L42) · [`Noise.GaussianWhite.IsProcess.zero`](../../LevyIntegration/Gaussian/Process.lean#L46) · [`Noise.GaussianWhite.IsProcess.sub`](../../LevyIntegration/Gaussian/Process.lean#L55) · [`Noise.GaussianWhite.IsProcess.add`](../../LevyIntegration/Gaussian/Process.lean#L64) · [`Noise.GaussianWhite.IsProcess.smul`](../../LevyIntegration/Gaussian/Process.lean#L73) · [`Noise.GaussianWhite.Integral.past_measurable`](../../LevyIntegration/Gaussian/Process.lean#L83) · [`Noise.GaussianWhite.IsProcess.adapted`](../../LevyIntegration/Gaussian/Process.lean#L92) · [`Noise.GaussianWhite.IsProcess.indistinguishable`](../../LevyIntegration/Gaussian/Process.lean#L114) · [`Noise.GaussianWhite.LocallyFiniteEnergy.stopAt`](../../LevyIntegration/Gaussian/Process.lean#L128) · [`Noise.GaussianWhite.IsProcess.stopped_countable`](../../LevyIntegration/Gaussian/Process.lean#L139) · [`Noise.GaussianWhite.IsProcess.stopped`](../../LevyIntegration/Gaussian/Process.lean#L159)
- **Definitions and types** · [`Noise.GaussianWhite.LocallyFiniteEnergy`](../../LevyIntegration/Gaussian/Process.lean#L22) · [`Noise.GaussianWhite.IsProcess`](../../LevyIntegration/Gaussian/Process.lean#L26)

## [Gaussian.Rectangle](../../LevyIntegration/Gaussian/Rectangle.lean)

Continuous Gaussian processes on predictable rectangles.

- **Results** · [`Noise.GaussianWhite.continuous_set`](../../LevyIntegration/Gaussian/Rectangle.lean#L102) · [`Noise.GaussianWhite.continuous_rectangle`](../../LevyIntegration/Gaussian/Rectangle.lean#L116)
- **Private proofs** · [`Noise.GaussianWhite.set_simple`](../../LevyIntegration/Gaussian/Rectangle.lean#L21) · [`Noise.GaussianWhite.set_increment`](../../LevyIntegration/Gaussian/Rectangle.lean#L30) · [`Noise.GaussianWhite.strip_bound`](../../LevyIntegration/Gaussian/Rectangle.lean#L48) · [`Noise.GaussianWhite.set_tail`](../../LevyIntegration/Gaussian/Rectangle.lean#L63)

## [Gaussian.Scattering](../../LevyIntegration/Gaussian/Scattering.lean)

Gaussian laws of set values and independence on disjoint supports.

- **Results** · [`Noise.GaussianWhite.Integral.smul`](../../LevyIntegration/Gaussian/Scattering.lean#L25) · [`Noise.GaussianWhite.Integral.sum_deterministic`](../../LevyIntegration/Gaussian/Scattering.lean#L32) · [`Noise.GaussianWhite.Integral.set_law`](../../LevyIntegration/Gaussian/Scattering.lean#L47) · [`Noise.GaussianWhite.Integral.phase_deterministic`](../../LevyIntegration/Gaussian/Scattering.lean#L57) · [`Noise.GaussianWhite.Integral.phase_sum_of_disjoint`](../../LevyIntegration/Gaussian/Scattering.lean#L68) · [`Noise.GaussianWhite.Integral.iIndepFun`](../../LevyIntegration/Gaussian/Scattering.lean#L111) · [`Noise.GaussianWhite.Integral.set_iIndepFun`](../../LevyIntegration/Gaussian/Scattering.lean#L120)
- **Private proofs** · [`Noise.GaussianWhite.independent_finite`](../../LevyIntegration/Gaussian/Scattering.lean#L84)

## [Gaussian.Separation](../../LevyIntegration/Gaussian/Separation.lean)

Separating the Gaussian squares from the retained jumps and drift.

- **Results** · [`Noise.GaussianWhite.separationFactor_finite`](../../LevyIntegration/Gaussian/Separation.lean#L28) · [`Noise.GaussianWhite.rare_events`](../../LevyIntegration/Gaussian/Separation.lean#L97) · [`Noise.GaussianWhite.separated_cell_bound`](../../LevyIntegration/Gaussian/Separation.lean#L122)
- **Definitions and types** · [`Noise.GaussianWhite.separationFactor`](../../LevyIntegration/Gaussian/Separation.lean#L26)
- **Private proofs** · [`Noise.GaussianWhite.clean_squares`](../../LevyIntegration/Gaussian/Separation.lean#L32) · [`Noise.GaussianWhite.point_probability`](../../LevyIntegration/Gaussian/Separation.lean#L72)

## [Gaussian.Test](../../LevyIntegration/Gaussian/Test.lean)

Spatial tests, Gaussian marginals and the common-time covariance.

- **Results** · [`Noise.GaussianWhite.Integral.test_law`](../../LevyIntegration/Gaussian/Test.lean#L20) · [`Noise.GaussianWhite.Integral.test_covariance`](../../LevyIntegration/Gaussian/Test.lean#L26) · [`Noise.GaussianWhite.test_exists`](../../LevyIntegration/Gaussian/Test.lean#L35) · [`Noise.GaussianWhite.ColoredIntegral.test_value`](../../LevyIntegration/Gaussian/Test.lean#L43) · [`Noise.GaussianWhite.colored_test_exists`](../../LevyIntegration/Gaussian/Test.lean#L48) · [`Noise.GaussianWhite.ColoredIntegral.test_covariance`](../../LevyIntegration/Gaussian/Test.lean#L54)

## [Gaussian.Version](../../LevyIntegration/Gaussian/Version.lean)

White and spatially colored Gaussian integral processes.

- **Results** · [`Noise.GaussianWhite.LocallyFiniteEnergy.stopAt_finite`](../../LevyIntegration/Gaussian/Version.lean#L23) · [`Noise.GaussianWhite.IsProcess.stoppedValue`](../../LevyIntegration/Gaussian/Version.lean#L29) · [`Noise.GaussianWhite.IsProcess.stopped_indistinguishable`](../../LevyIntegration/Gaussian/Version.lean#L41) · [`Noise.GaussianWhite.exists_continuous`](../../LevyIntegration/Gaussian/Version.lean#L52) · [`Noise.GaussianWhite.continuous_local_martingale`](../../LevyIntegration/Gaussian/Version.lean#L77) · [`Noise.GaussianWhite.process_criterion`](../../LevyIntegration/Gaussian/Version.lean#L90) · [`Noise.GaussianWhite.IsColoredProcess.value`](../../LevyIntegration/Gaussian/Version.lean#L108) · [`Noise.GaussianWhite.IsColoredProcess.stopped`](../../LevyIntegration/Gaussian/Version.lean#L118) · [`Noise.GaussianWhite.colored_process_criterion`](../../LevyIntegration/Gaussian/Version.lean#L130)
- **Definitions and types** · [`Noise.GaussianWhite.IsColoredProcess`](../../LevyIntegration/Gaussian/Version.lean#L101)

## [Gaussian.White](../../LevyIntegration/Gaussian/White.lean)

Predictable white-noise isometry, integral representatives and mean bound.

- **Results** · [`Noise.SimpleField.finite_energy`](../../LevyIntegration/Gaussian/White.lean#L45) · [`Noise.GaussianWhite.exists_integral`](../../LevyIntegration/Gaussian/White.lean#L71) · [`Noise.GaussianWhite.Integral.unique`](../../LevyIntegration/Gaussian/White.lean#L80) · [`Noise.GaussianWhite.Integral.memLp`](../../LevyIntegration/Gaussian/White.lean#L87) · [`Noise.GaussianWhite.Integral.sub`](../../LevyIntegration/Gaussian/White.lean#L91) · [`Noise.GaussianWhite.Integral.isometry`](../../LevyIntegration/Gaussian/White.lean#L99) · [`Noise.GaussianWhite.Integral.mean_zero`](../../LevyIntegration/Gaussian/White.lean#L106) · [`Noise.GaussianWhite.Integral.gaussian`](../../LevyIntegration/Gaussian/White.lean#L110) · [`Noise.GaussianWhite.mean_le`](../../LevyIntegration/Gaussian/White.lean#L132)
- **Definitions and types** · [`Noise.GaussianWhite`](../../LevyIntegration/Gaussian/White.lean#L28) · [`Noise.GaussianWhite.Integral`](../../LevyIntegration/Gaussian/White.lean#L68) · [`Noise.GaussianWhite.rule`](../../LevyIntegration/Gaussian/White.lean#L125)

## [Gaussian](../../LevyIntegration/Gaussian.lean)

Gaussian and mixed Lévy bases and their Daniell extensions.
