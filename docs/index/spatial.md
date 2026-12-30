# Spatial control measures, intrinsic integration and calculus

[All topics](../../README.md#complete-declaration-index)

Names omit the leading `LevyIntegration.` namespace. Links open the declaration in its source file.

## [Spatial.Basis](../../LevyIntegration/Spatial/Basis.lean)

Space–time Lévy integration over a general spatial space.

- **Results** · [`Spatial.Transport.model_mass`](../../LevyIntegration/Spatial/Basis.lean#L56) · [`Spatial.Transport.admissible_iff`](../../LevyIntegration/Spatial/Basis.lean#L61) · [`Spatial.Transport.daniell_criterion`](../../LevyIntegration/Spatial/Basis.lean#L65) · [`Spatial.Transport.integral_criterion`](../../LevyIntegration/Spatial/Basis.lean#L70) · [`Spatial.Transport.local_iff`](../../LevyIntegration/Spatial/Basis.lean#L75) · [`Spatial.Transport.process_criterion`](../../LevyIntegration/Spatial/Basis.lean#L81)
- **Definitions and types** · [`Spatial.Transport.triplet`](../../LevyIntegration/Spatial/Basis.lean#L36) · [`Spatial.Transport.model`](../../LevyIntegration/Spatial/Basis.lean#L44) · [`Spatial.Transport.IsIntegral`](../../LevyIntegration/Spatial/Basis.lean#L46) · [`Spatial.Transport.IsProcess`](../../LevyIntegration/Spatial/Basis.lean#L49) · [`Spatial.Transport.Admissible`](../../LevyIntegration/Spatial/Basis.lean#L52)

## [Spatial.Control](../../LevyIntegration/Spatial/Control.lean)

The spatial control measure and its pullback.

- **Results** · [`Spatial.Transport.measurable_preimage`](../../LevyIntegration/Spatial/Control.lean#L42) · [`Spatial.Transport.control_preimage`](../../LevyIntegration/Spatial/Control.lean#L45) · [`Spatial.Transport.lift_indicator`](../../LevyIntegration/Spatial/Control.lean#L66)
- **Definitions and types** · [`Spatial.control`](../../LevyIntegration/Spatial/Control.lean#L25) · [`Spatial.Window`](../../LevyIntegration/Spatial/Control.lean#L31) · [`Spatial.Transport.preimage`](../../LevyIntegration/Spatial/Control.lean#L40) · [`Spatial.Transport.window`](../../LevyIntegration/Spatial/Control.lean#L62)
- **Instances** · [`Spatial.instSigmaFiniteProdRealControl`](../../LevyIntegration/Spatial/Control.lean#L28)

## [Spatial.Fields](../../LevyIntegration/Spatial/Fields.lean)

Pullback of general predictable fields.

- **Results** · [`Spatial.predictableSpace_iff`](../../LevyIntegration/Spatial/Fields.lean#L38) · [`Spatial.point_predictable`](../../LevyIntegration/Spatial/Fields.lean#L51) · [`Spatial.beforeTime_predictable`](../../LevyIntegration/Spatial/Fields.lean#L58) · [`Spatial.stopped_predictable`](../../LevyIntegration/Spatial/Fields.lean#L64) · [`Spatial.Transport.parameter_predictable`](../../LevyIntegration/Spatial/Fields.lean#L86) · [`Spatial.Transport.pull_predictable`](../../LevyIntegration/Spatial/Fields.lean#L101) · [`Spatial.Transport.pull_apply`](../../LevyIntegration/Spatial/Fields.lean#L107) · [`Spatial.Transport.pull_beforeTime`](../../LevyIntegration/Spatial/Fields.lean#L112) · [`Spatial.Transport.pull_stopped`](../../LevyIntegration/Spatial/Fields.lean#L119)
- **Definitions and types** · [`Spatial.Integrand`](../../LevyIntegration/Spatial/Fields.lean#L28) · [`Spatial.predictableSpace`](../../LevyIntegration/Spatial/Fields.lean#L30) · [`Spatial.beforeTime`](../../LevyIntegration/Spatial/Fields.lean#L45) · [`Spatial.stopped`](../../LevyIntegration/Spatial/Fields.lean#L48) · [`Spatial.Transport.parameter`](../../LevyIntegration/Spatial/Fields.lean#L84) · [`Spatial.Transport.pull`](../../LevyIntegration/Spatial/Fields.lean#L98)

## [Spatial.Intervals](../../LevyIntegration/Spatial/Intervals.lean)

Lebesgue volume on countably many disjoint unit intervals.

- **Results** · [`Spatial.place_lt`](../../LevyIntegration/Spatial/Intervals.lean#L26) · [`Spatial.place_embedding`](../../LevyIntegration/Spatial/Intervals.lean#L31) · [`Spatial.block_volume`](../../LevyIntegration/Spatial/Intervals.lean#L42) · [`Spatial.intervals_apply`](../../LevyIntegration/Spatial/Intervals.lean#L51)
- **Definitions and types** · [`Spatial.place`](../../LevyIntegration/Spatial/Intervals.lean#L24)

## [Spatial.Law](../../LevyIntegration/Spatial/Law.lean)

Joint laws of deterministic spatial integrals.

- **Results** · [`Spatial.Transport.lift_measurable`](../../LevyIntegration/Spatial/Law.lean#L36) · [`Spatial.Transport.lift_inside`](../../LevyIntegration/Spatial/Law.lean#L39) · [`Spatial.Transport.lift_outside`](../../LevyIntegration/Spatial/Law.lean#L42) · [`Spatial.Transport.pull_deterministic`](../../LevyIntegration/Spatial/Law.lean#L45) · [`Spatial.Transport.deterministic_criterion`](../../LevyIntegration/Spatial/Law.lean#L50) · [`Spatial.Transport.exponent_measurable`](../../LevyIntegration/Spatial/Law.lean#L55) · [`Spatial.Transport.charFun`](../../LevyIntegration/Spatial/Law.lean#L60) · [`Spatial.Transport.charFun_pi`](../../LevyIntegration/Spatial/Law.lean#L71) · [`Spatial.Transport.independently_scattered`](../../LevyIntegration/Spatial/Law.lean#L88)
- **Definitions and types** · [`Spatial.Transport.lift`](../../LevyIntegration/Spatial/Law.lean#L34)

## [Spatial.Random](../../LevyIntegration/Spatial/Random.lean)

The Daniell criterion and stopped process for spatially varying predictable triplets.

- **Results** · [`Spatial.Transport.random_mass`](../../LevyIntegration/Spatial/Random.lean#L38) · [`Spatial.Transport.random_daniell_criterion`](../../LevyIntegration/Spatial/Random.lean#L44) · [`Spatial.Transport.beforeTime_measurable`](../../LevyIntegration/Spatial/Random.lean#L50) · [`Spatial.Transport.random_process_criterion`](../../LevyIntegration/Spatial/Random.lean#L54)
- **Definitions and types** · [`Spatial.Transport.randomModel`](../../LevyIntegration/Spatial/Random.lean#L36)

## [Spatial.Transfer](../../LevyIntegration/Spatial/Transfer.lean)

Change of variables on the active domain.

- **Results** · [`Spatial.Transport.extend_eq`](../../LevyIntegration/Spatial/Transfer.lean#L32) · [`Spatial.Transport.lintegral`](../../LevyIntegration/Spatial/Transfer.lean#L40) · [`Spatial.Transport.integral`](../../LevyIntegration/Spatial/Transfer.lean#L49) · [`Spatial.Transport.pull_inside`](../../LevyIntegration/Spatial/Transfer.lean#L61) · [`Spatial.Transport.pull_outside`](../../LevyIntegration/Spatial/Transfer.lean#L65) · [`Spatial.Transport.mass`](../../LevyIntegration/Spatial/Transfer.lean#L68)

## [Spatial.Transport](../../LevyIntegration/Spatial/Transport.lean)

Time-preserving transport to a general spatial measure.

- **Results** · [`Spatial.Transport.point_measurable`](../../LevyIntegration/Spatial/Transport.lean#L39) · [`Spatial.Transport.loc_measurable`](../../LevyIntegration/Spatial/Transport.lean#L41) · [`Spatial.Transport.coord_preserving`](../../LevyIntegration/Spatial/Transport.lean#L46) · [`Spatial.Transport.exists_fiberwise`](../../LevyIntegration/Spatial/Transport.lean#L58) · [`Spatial.Transport.exists_kernel`](../../LevyIntegration/Spatial/Transport.lean#L78) · [`Spatial.Transport.ofKernel_fiberwise`](../../LevyIntegration/Spatial/Transport.lean#L88) · [`Spatial.Transport.exists_measure_fiberwise`](../../LevyIntegration/Spatial/Transport.lean#L92) · [`Spatial.Transport.ofMeasure_fiberwise`](../../LevyIntegration/Spatial/Transport.lean#L101)
- **Definitions and types** · [`Spatial.Transport`](../../LevyIntegration/Spatial/Transport.lean#L27) · [`Spatial.Transport.point`](../../LevyIntegration/Spatial/Transport.lean#L37) · [`Spatial.Transport.coord`](../../LevyIntegration/Spatial/Transport.lean#L43) · [`Spatial.Transport.Fiberwise`](../../LevyIntegration/Spatial/Transport.lean#L52) · [`Spatial.Transport.ofKernel`](../../LevyIntegration/Spatial/Transport.lean#L84) · [`Spatial.Transport.ofMeasure`](../../LevyIntegration/Spatial/Transport.lean#L97)

## [Spatial.Uniform](../../LevyIntegration/Spatial/Uniform.lean)

A Lebesgue representation of s-finite kernels.

- **Results** · [`Spatial.sample_real`](../../LevyIntegration/Spatial/Uniform.lean#L25) · [`Spatial.sample_space`](../../LevyIntegration/Spatial/Uniform.lean#L63)

## [Spatial.Values](../../LevyIntegration/Spatial/Values.lean)

Independently scattered values on general finite-control sets.

- **Results** · [`Spatial.Transport.value_integral`](../../LevyIntegration/Spatial/Values.lean#L38) · [`Spatial.Transport.levy_khintchine`](../../LevyIntegration/Spatial/Values.lean#L44) · [`Spatial.Transport.disjoint_windows`](../../LevyIntegration/Spatial/Values.lean#L52) · [`Spatial.Transport.value_independent`](../../LevyIntegration/Spatial/Values.lean#L57) · [`Spatial.Transport.countably_additive_ae`](../../LevyIntegration/Spatial/Values.lean#L62)
- **Definitions and types** · [`Spatial.Transport.value`](../../LevyIntegration/Spatial/Values.lean#L35)

## [Spatial](../../LevyIntegration/Spatial.lean)

Integration against space–time Lévy bases on standard Borel spatial spaces.


## [SpatialCalculus.Canonical](../../LevyIntegration/SpatialCalculus/Canonical.lean)

Characteristics and calculus on the canonical space.

- **Results** · [`Spatial.Transport.characteristics`](../../LevyIntegration/SpatialCalculus/Canonical.lean#L39) · [`Spatial.Transport.ito_of_fields`](../../LevyIntegration/SpatialCalculus/Canonical.lean#L48) · [`Spatial.Transport.exists_unique_doleansDade`](../../LevyIntegration/SpatialCalculus/Canonical.lean#L67)
- **Definitions and types** · [`Spatial.Transport.SolvesExponential`](../../LevyIntegration/SpatialCalculus/Canonical.lean#L61)

## [SpatialCalculus.Characteristics](../../LevyIntegration/SpatialCalculus/Characteristics.lean)

Semimartingale characteristics on the original space.

- **Results** · [`Spatial.Transport.Represents.compensator_formula`](../../LevyIntegration/SpatialCalculus/Characteristics.lean#L38) · [`Spatial.Transport.Represents.characteristics`](../../LevyIntegration/SpatialCalculus/Characteristics.lean#L69)

## [SpatialCalculus.Covariance](../../LevyIntegration/SpatialCalculus/Covariance.lean)

Spatial formulas for drift and continuous quadratic covariation.

- **Results** · [`Spatial.Transport.Represents.driftProcess`](../../LevyIntegration/SpatialCalculus/Covariance.lean#L45) · [`Spatial.Transport.Represents.bracket`](../../LevyIntegration/SpatialCalculus/Covariance.lean#L58) · [`Spatial.Transport.Fiberwise.integral`](../../LevyIntegration/SpatialCalculus/Covariance.lean#L72) · [`Spatial.Transport.Represents.density`](../../LevyIntegration/SpatialCalculus/Covariance.lean#L94)
- **Definitions and types** · [`Spatial.Transport.driftProcess`](../../LevyIntegration/SpatialCalculus/Covariance.lean#L37) · [`Spatial.Transport.covariance`](../../LevyIntegration/SpatialCalculus/Covariance.lean#L41) · [`Spatial.Transport.covariationDensity`](../../LevyIntegration/SpatialCalculus/Covariance.lean#L90)

## [SpatialCalculus.Exponential](../../LevyIntegration/SpatialCalculus/Exponential.lean)

Signed stochastic exponentials for predictable spatial triplets.

- **Results** · [`Spatial.Transport.Represents.exists_unique_doleansDade`](../../LevyIntegration/SpatialCalculus/Exponential.lean#L41)

## [SpatialCalculus.Gradient](../../LevyIntegration/SpatialCalculus/Gradient.lean)

Predictability of spatial left limits and first derivatives.

- **Results** · [`Spatial.lag_predictable`](../../LevyIntegration/SpatialCalculus/Gradient.lean#L37) · [`Spatial.lag_eq_leftLim`](../../LevyIntegration/SpatialCalculus/Gradient.lean#L54) · [`Spatial.gradient_predictable`](../../LevyIntegration/SpatialCalculus/Gradient.lean#L63) · [`Spatial.Transport.pull_lag_mul`](../../LevyIntegration/SpatialCalculus/Gradient.lean#L80) · [`Spatial.Transport.pull_gradient`](../../LevyIntegration/SpatialCalculus/Gradient.lean#L89)
- **Definitions and types** · [`Spatial.lag`](../../LevyIntegration/SpatialCalculus/Gradient.lean#L34) · [`Spatial.gradient`](../../LevyIntegration/SpatialCalculus/Gradient.lean#L59)

## [SpatialCalculus.Ito](../../LevyIntegration/SpatialCalculus/Ito.lean)

Jacod–Shiryaev formula with a spatial control kernel.

- **Results** · [`Spatial.Transport.Represents.ito_of_fields`](../../LevyIntegration/SpatialCalculus/Ito.lean#L42)

## [SpatialCalculus](../../LevyIntegration/SpatialCalculus.lean)

Spatial semimartingale characteristics, Itô formula and stochastic exponentials.


## [SpatialDaniell.Approximation](../../LevyIntegration/SpatialDaniell/Approximation.lean)

Inward approximation with simultaneous support and rate cutoffs.

- **Results** · [`Spatial.Transport.test_of_bound`](../../LevyIntegration/SpatialDaniell/Approximation.lean#L39) · [`Spatial.Transport.rate_one_measurable`](../../LevyIntegration/SpatialDaniell/Approximation.lean#L65) · [`Spatial.Transport.approximation`](../../LevyIntegration/SpatialDaniell/Approximation.lean#L70)
- **Definitions and types** · [`Spatial.Transport.Test`](../../LevyIntegration/SpatialDaniell/Approximation.lean#L34)

## [SpatialDaniell.Criterion](../../LevyIntegration/SpatialDaniell/Criterion.lean)

Spatial Daniell criteria on σ-finite control spaces.

- **Results** · [`Spatial.Transport.Represents.mass`](../../LevyIntegration/SpatialDaniell/Criterion.lean#L33) · [`Spatial.Transport.Represents.admissible`](../../LevyIntegration/SpatialDaniell/Criterion.lean#L41) · [`Spatial.Transport.Represents.locally`](../../LevyIntegration/SpatialDaniell/Criterion.lean#L46) · [`Spatial.Transport.intrinsic_criterion`](../../LevyIntegration/SpatialDaniell/Criterion.lean#L58) · [`Spatial.Transport.extension_criterion`](../../LevyIntegration/SpatialDaniell/Criterion.lean#L64) · [`Spatial.Transport.intrinsic_integrable_iff`](../../LevyIntegration/SpatialDaniell/Criterion.lean#L75) · [`Spatial.Transport.intrinsic_extension_iff`](../../LevyIntegration/SpatialDaniell/Criterion.lean#L80) · [`Spatial.Transport.intrinsic_process_iff`](../../LevyIntegration/SpatialDaniell/Criterion.lean#L84)

## [SpatialDaniell.Extension](../../LevyIntegration/SpatialDaniell/Extension.lean)

Closure of the spatial simple tests in their own Daniell mean.

- **Results** · [`Spatial.Transport.Extension.integrable`](../../LevyIntegration/SpatialDaniell/Extension.lean#L42) · [`Spatial.Transport.mean_iff_cap`](../../LevyIntegration/SpatialDaniell/Extension.lean#L48) · [`Spatial.Transport.extension_of_integral`](../../LevyIntegration/SpatialDaniell/Extension.lean#L58) · [`Spatial.Transport.extension_transport`](../../LevyIntegration/SpatialDaniell/Extension.lean#L73) · [`Spatial.Transport.spatial_extension_iff`](../../LevyIntegration/SpatialDaniell/Extension.lean#L81) · [`Spatial.Transport.spatial_integrable_iff`](../../LevyIntegration/SpatialDaniell/Extension.lean#L86)
- **Definitions and types** · [`Spatial.Transport.DaniellIntegrable`](../../LevyIntegration/SpatialDaniell/Extension.lean#L33) · [`Spatial.Transport.Extension`](../../LevyIntegration/SpatialDaniell/Extension.lean#L37)

## [SpatialDaniell.Laws](../../LevyIntegration/SpatialDaniell/Laws.lean)

Linearity and stopping for the canonical spatial Lévy process.

- **Results** · [`Spatial.Transport.IsIntegral.measurable`](../../LevyIntegration/SpatialDaniell/Laws.lean#L33) · [`Spatial.Transport.IsIntegral.congr`](../../LevyIntegration/SpatialDaniell/Laws.lean#L36) · [`Spatial.Transport.IsIntegral.unique`](../../LevyIntegration/SpatialDaniell/Laws.lean#L39) · [`Spatial.Transport.IsIntegral.agree`](../../LevyIntegration/SpatialDaniell/Laws.lean#L42) · [`Spatial.Transport.IsIntegral.add`](../../LevyIntegration/SpatialDaniell/Laws.lean#L50) · [`Spatial.Transport.IsIntegral.sub`](../../LevyIntegration/SpatialDaniell/Laws.lean#L54) · [`Spatial.Transport.IsIntegral.smul`](../../LevyIntegration/SpatialDaniell/Laws.lean#L58) · [`Spatial.Transport.IsIntegral.dominated`](../../LevyIntegration/SpatialDaniell/Laws.lean#L62) · [`Spatial.Transport.IsIntegral.tendsto_of_dominated`](../../LevyIntegration/SpatialDaniell/Laws.lean#L69) · [`Spatial.Transport.IsIntegral.countably_additive`](../../LevyIntegration/SpatialDaniell/Laws.lean#L76) · [`Spatial.Transport.IsProcess.value`](../../LevyIntegration/SpatialDaniell/Laws.lean#L82) · [`Spatial.Transport.IsProcess.add`](../../LevyIntegration/SpatialDaniell/Laws.lean#L86) · [`Spatial.Transport.IsProcess.adapted`](../../LevyIntegration/SpatialDaniell/Laws.lean#L90) · [`Spatial.Transport.IsProcess.cadlag`](../../LevyIntegration/SpatialDaniell/Laws.lean#L93) · [`Spatial.Transport.IsProcess.indistinguishable`](../../LevyIntegration/SpatialDaniell/Laws.lean#L97) · [`Spatial.Transport.IsProcess.stoppedValue`](../../LevyIntegration/SpatialDaniell/Laws.lean#L103)

## [SpatialDaniell.Limits](../../LevyIntegration/SpatialDaniell/Limits.lean)

Approximation and maximal bounds for the canonical spatial basis.

- **Results** · [`Spatial.Transport.IsProcess.sub`](../../LevyIntegration/SpatialDaniell/Limits.lean#L35) · [`Spatial.Transport.IsProcess.stopped`](../../LevyIntegration/SpatialDaniell/Limits.lean#L39) · [`Spatial.Transport.IsProcess.maximal`](../../LevyIntegration/SpatialDaniell/Limits.lean#L47) · [`Spatial.Transport.IsProcess.ucp`](../../LevyIntegration/SpatialDaniell/Limits.lean#L54) · [`Spatial.Transport.IsProcess.uniform_approximation`](../../LevyIntegration/SpatialDaniell/Limits.lean#L66)

## [SpatialDaniell.Linear](../../LevyIntegration/SpatialDaniell/Linear.lean)

Algebra, locality and dominated convergence of spatial Lévy integrals.

- **Results** · [`Spatial.Transport.pull_add`](../../LevyIntegration/SpatialDaniell/Linear.lean#L35) · [`Spatial.Transport.pull_smul`](../../LevyIntegration/SpatialDaniell/Linear.lean#L44) · [`Spatial.Transport.pull_indicator`](../../LevyIntegration/SpatialDaniell/Linear.lean#L53) · [`Spatial.Transport.dominated`](../../LevyIntegration/SpatialDaniell/Linear.lean#L65) · [`Spatial.Transport.tendsto_of_dominated`](../../LevyIntegration/SpatialDaniell/Linear.lean#L78) · [`Spatial.Transport.countably_additive`](../../LevyIntegration/SpatialDaniell/Linear.lean#L87)

## [SpatialDaniell.Lower](../../LevyIntegration/SpatialDaniell/Lower.lean)

Recover the corrected drift and the full integrability condition.

- **Results** · [`Spatial.Transport.oriented_predictable`](../../LevyIntegration/SpatialDaniell/Lower.lean#L41) · [`Spatial.Transport.oriented_dom`](../../LevyIntegration/SpatialDaniell/Lower.lean#L50) · [`Spatial.Transport.pull_oriented`](../../LevyIntegration/SpatialDaniell/Lower.lean#L55) · [`Spatial.Transport.cap_le_of_admissible`](../../LevyIntegration/SpatialDaniell/Lower.lean#L64) · [`Spatial.Transport.cap_le`](../../LevyIntegration/SpatialDaniell/Lower.lean#L82)
- **Definitions and types** · [`Spatial.Transport.oriented`](../../LevyIntegration/SpatialDaniell/Lower.lean#L37)

## [SpatialDaniell.Maximal](../../LevyIntegration/SpatialDaniell/Maximal.lean)

Maximal estimate and uniform convergence in the intrinsic spatial mean.

- **Results** · [`Spatial.Transport.Represents.maximal`](../../LevyIntegration/SpatialDaniell/Maximal.lean#L36) · [`Spatial.Transport.Represents.ucp`](../../LevyIntegration/SpatialDaniell/Maximal.lean#L53) · [`Spatial.Transport.ucp_of_dominated`](../../LevyIntegration/SpatialDaniell/Maximal.lean#L68)

## [SpatialDaniell.Mean](../../LevyIntegration/SpatialDaniell/Mean.lean)

The intrinsic Daniell mean on spatial simple tests.

- **Results** · [`Spatial.Transport.capNorm_le`](../../LevyIntegration/SpatialDaniell/Mean.lean#L38) · [`Spatial.Transport.mean_mono`](../../LevyIntegration/SpatialDaniell/Mean.lean#L43) · [`Spatial.Transport.pull_mono`](../../LevyIntegration/SpatialDaniell/Mean.lean#L49) · [`Spatial.Transport.pull_sub`](../../LevyIntegration/SpatialDaniell/Mean.lean#L58) · [`Spatial.Transport.pull_limit`](../../LevyIntegration/SpatialDaniell/Mean.lean#L67) · [`Spatial.Transport.mean_le`](../../LevyIntegration/SpatialDaniell/Mean.lean#L76) · [`Spatial.Transport.mean_bound`](../../LevyIntegration/SpatialDaniell/Mean.lean#L83)
- **Definitions and types** · [`Spatial.Transport.mean`](../../LevyIntegration/SpatialDaniell/Mean.lean#L34)

## [SpatialDaniell.Scalar](../../LevyIntegration/SpatialDaniell/Scalar.lean)

Scalar characterization in the intrinsic spatial mean.

- **Results** · [`Spatial.Transport.scaling_iff`](../../LevyIntegration/SpatialDaniell/Scalar.lean#L36) · [`Spatial.Transport.intrinsic_scaling_iff`](../../LevyIntegration/SpatialDaniell/Scalar.lean#L51)

## [SpatialDaniell.Signs](../../LevyIntegration/SpatialDaniell/Signs.lean)

Deterministic time signs do not distinguish spatial fibers.

- **Results** · [`Spatial.Transport.sign_measurable`](../../LevyIntegration/SpatialDaniell/Signs.lean#L42) · [`Spatial.Transport.sign_bound`](../../LevyIntegration/SpatialDaniell/Signs.lean#L47) · [`Spatial.Transport.signed_predictable`](../../LevyIntegration/SpatialDaniell/Signs.lean#L66) · [`Spatial.Transport.signed_dom`](../../LevyIntegration/SpatialDaniell/Signs.lean#L72) · [`Spatial.Transport.pull_signed`](../../LevyIntegration/SpatialDaniell/Signs.lean#L78) · [`Spatial.Transport.signed_integral`](../../LevyIntegration/SpatialDaniell/Signs.lean#L97)
- **Definitions and types** · [`Spatial.Transport.signWeight`](../../LevyIntegration/SpatialDaniell/Signs.lean#L38) · [`Spatial.Transport.signed`](../../LevyIntegration/SpatialDaniell/Signs.lean#L63)

## [SpatialDaniell.Simple](../../LevyIntegration/SpatialDaniell/Simple.lean)

Daniell tests on the target space.

- **Results** · [`Spatial.Simple.sub`](../../LevyIntegration/SpatialDaniell/Simple.lean#L34) · [`Spatial.Transport.measure_preimage`](../../LevyIntegration/SpatialDaniell/Simple.lean#L50) · [`Spatial.Transport.pull_simple`](../../LevyIntegration/SpatialDaniell/Simple.lean#L56) · [`Spatial.Transport.represents_random`](../../LevyIntegration/SpatialDaniell/Simple.lean#L83) · [`Spatial.Transport.represents_model`](../../LevyIntegration/SpatialDaniell/Simple.lean#L93)
- **Definitions and types** · [`Spatial.Simple`](../../LevyIntegration/SpatialDaniell/Simple.lean#L30) · [`Spatial.Transport.Represents`](../../LevyIntegration/SpatialDaniell/Simple.lean#L74)

## [SpatialDaniell.Uniform](../../LevyIntegration/SpatialDaniell/Uniform.lean)

Uniform approximation of spatial processes by admissible simple fields.

- **Results** · [`Spatial.Transport.Represents.uniform_approximation`](../../LevyIntegration/SpatialDaniell/Uniform.lean#L37)

## [SpatialDaniell.Variation](../../LevyIntegration/SpatialDaniell/Variation.lean)

The spatial mean controls the quadratic variation.

- **Results** · [`Spatial.Transport.qsum_bound`](../../LevyIntegration/SpatialDaniell/Variation.lean#L40) · [`Spatial.Transport.variation_bound`](../../LevyIntegration/SpatialDaniell/Variation.lean#L57)

## [SpatialDaniell.Weight](../../LevyIntegration/SpatialDaniell/Weight.lean)

A weight can be absorbed into the spatial triplets.

- **Results** · [`Spatial.Transport.pull_mul`](../../LevyIntegration/SpatialDaniell/Weight.lean#L36) · [`Spatial.Transport.Represents.weighted`](../../LevyIntegration/SpatialDaniell/Weight.lean#L43) · [`Spatial.Transport.weighted_integral`](../../LevyIntegration/SpatialDaniell/Weight.lean#L62) · [`Spatial.Transport.weighted_process`](../../LevyIntegration/SpatialDaniell/Weight.lean#L68) · [`Spatial.Transport.associativity`](../../LevyIntegration/SpatialDaniell/Weight.lean#L76) · [`Spatial.Transport.weighted_integrable_iff`](../../LevyIntegration/SpatialDaniell/Weight.lean#L82) · [`Spatial.Transport.weighted_mean`](../../LevyIntegration/SpatialDaniell/Weight.lean#L89)

## [SpatialDaniell](../../LevyIntegration/SpatialDaniell.lean)

Intrinsic spatial Daniell means using only tests on the target space.
