# Predictable coefficients, inhomogeneous bases and measurable triplets

[All topics](../../README.md#complete-declaration-index)

Names omit the leading `LevyIntegration.` namespace. Links open the declaration in its source file.

## [Inhomogeneous.Additivity](../../LevyIntegration/Inhomogeneous/Additivity.lean)

Countable additivity almost surely for each disjoint sequence.

- **Results** · [`LevyKernel.countably_additive_ae`](../../LevyIntegration/Inhomogeneous/Additivity.lean#L24) · [`Source.Triplet.countably_additive_ae`](../../LevyIntegration/Inhomogeneous/Additivity.lean#L36)

## [Inhomogeneous.Control](../../LevyIntegration/Inhomogeneous/Control.lean)

The σ-finite control measure of an inhomogeneous kernel.

- **Results** · [`LevyKernel.rate_zero`](../../LevyIntegration/Inhomogeneous/Control.lean#L24) · [`LevyKernel.rate_one`](../../LevyIntegration/Inhomogeneous/Control.lean#L27) · [`LevyKernel.rate_meas`](../../LevyIntegration/Inhomogeneous/Control.lean#L31) · [`LevyKernel.rate_finite`](../../LevyIntegration/Inhomogeneous/Control.lean#L36) · [`LevyKernel.control_apply`](../../LevyIntegration/Inhomogeneous/Control.lean#L47) · [`LevyKernel.window_iff`](../../LevyIntegration/Inhomogeneous/Control.lean#L57)
- **Definitions and types** · [`LevyKernel.control`](../../LevyIntegration/Inhomogeneous/Control.lean#L41) · [`LevyKernel.Window`](../../LevyIntegration/Inhomogeneous/Control.lean#L55)
- **Instances** · [`LevyKernel.instSigmaFiniteSTControl`](../../LevyIntegration/Inhomogeneous/Control.lean#L44)

## [Inhomogeneous.Data](../../LevyIntegration/Inhomogeneous/Data.lean)

Deterministic space–time Lévy kernels.

- **Results** · [`LevyKernel.transformed_meas`](../../LevyIntegration/Inhomogeneous/Data.lean#L51) · [`LevyKernel.admissible_iff`](../../LevyIntegration/Inhomogeneous/Data.lean#L57) · [`LevyKernel.integrable_iff`](../../LevyIntegration/Inhomogeneous/Data.lean#L62) · [`LevyKernel.corrected_meas`](../../LevyIntegration/Inhomogeneous/Data.lean#L66) · [`LevyKernel.components_iff`](../../LevyIntegration/Inhomogeneous/Data.lean#L74)
- **Definitions and types** · [`LevyKernel`](../../LevyIntegration/Inhomogeneous/Data.lean#L22) · [`LevyKernel.model`](../../LevyIntegration/Inhomogeneous/Data.lean#L33) · [`LevyKernel.corrected`](../../LevyIntegration/Inhomogeneous/Data.lean#L43) · [`LevyKernel.rate`](../../LevyIntegration/Inhomogeneous/Data.lean#L46) · [`LevyKernel.transformed`](../../LevyIntegration/Inhomogeneous/Data.lean#L49) · [`LevyKernel.IntegrableField`](../../LevyIntegration/Inhomogeneous/Data.lean#L54)

## [Inhomogeneous.Exponent](../../LevyIntegration/Inhomogeneous/Exponent.lean)

Pointwise exponent and the correction for transformed jump sizes.

- **Results** · [`LevyKernel.exponent_zero`](../../LevyIntegration/Inhomogeneous/Exponent.lean#L27) · [`LevyKernel.jumpTerm_scale`](../../LevyIntegration/Inhomogeneous/Exponent.lean#L30) · [`LevyKernel.scaled_exponent`](../../LevyIntegration/Inhomogeneous/Exponent.lean#L50) · [`LevyKernel.IntegrableField.diffusion_memLp`](../../LevyIntegration/Inhomogeneous/Exponent.lean#L61) · [`LevyKernel.IntegrableField.exponent_integral`](../../LevyIntegration/Inhomogeneous/Exponent.lean#L71)
- **Definitions and types** · [`LevyKernel.exponent`](../../LevyIntegration/Inhomogeneous/Exponent.lean#L23)

## [Inhomogeneous.Future](../../LevyIntegration/Inhomogeneous/Future.lean)

Conditional characteristic functions of inhomogeneous integrals.

- **Results** · [`LevyKernel.future_vector`](../../LevyIntegration/Inhomogeneous/Future.lean#L27) · [`LevyKernel.future_indep`](../../LevyIntegration/Inhomogeneous/Future.lean#L39) · [`LevyKernel.phase_future`](../../LevyIntegration/Inhomogeneous/Future.lean#L47)

## [Inhomogeneous.Joint](../../LevyIntegration/Inhomogeneous/Joint.lean)

Joint characteristic functions for finite families.

- **Results** · [`LevyKernel.weighted_sum`](../../LevyIntegration/Inhomogeneous/Joint.lean#L25) · [`LevyKernel.charFun_pi`](../../LevyIntegration/Inhomogeneous/Joint.lean#L38)

## [Inhomogeneous.Law](../../LevyIntegration/Inhomogeneous/Law.lean)

Scalar Lévy–Khintchine formula for inhomogeneous characteristics.

- **Results** · [`LevyKernel.components`](../../LevyIntegration/Inhomogeneous/Law.lean#L27) · [`LevyKernel.independent`](../../LevyIntegration/Inhomogeneous/Law.lean#L50) · [`LevyKernel.charFun`](../../LevyIntegration/Inhomogeneous/Law.lean#L64)
- **Definitions and types** · [`LevyKernel.driftValue`](../../LevyIntegration/Inhomogeneous/Law.lean#L24) · [`LevyKernel.logCharacteristic`](../../LevyIntegration/Inhomogeneous/Law.lean#L60)

## [Inhomogeneous.Maximal](../../LevyIntegration/Inhomogeneous/Maximal.lean)

An Ottaviani bound for infinite tails.

- **Results** · [`IndependentSeries.first_measurable`](../../LevyIntegration/Inhomogeneous/Maximal.lean#L26) · [`IndependentSeries.first_bound`](../../LevyIntegration/Inhomogeneous/Maximal.lean#L37) · [`IndependentSeries.maximal`](../../LevyIntegration/Inhomogeneous/Maximal.lean#L63)
- **Definitions and types** · [`IndependentSeries.errorSet`](../../LevyIntegration/Inhomogeneous/Maximal.lean#L19) · [`IndependentSeries.excursions`](../../LevyIntegration/Inhomogeneous/Maximal.lean#L22)

## [Inhomogeneous.Scattering](../../LevyIntegration/Inhomogeneous/Scattering.lean)

Independent scattering on essentially disjoint supports.

- **Results** · [`LevyKernel.integrated_charFun`](../../LevyIntegration/Inhomogeneous/Scattering.lean#L27) · [`LevyKernel.integrated_charFun_pi`](../../LevyIntegration/Inhomogeneous/Scattering.lean#L34) · [`LevyKernel.independently_scattered`](../../LevyIntegration/Inhomogeneous/Scattering.lean#L76)
- **Private proofs** · [`LevyKernel.independent_finite`](../../LevyIntegration/Inhomogeneous/Scattering.lean#L44)

## [Inhomogeneous.Series](../../LevyIntegration/Inhomogeneous/Series.lean)

Almost sure convergence of an independent series converging in probability.

- **Results** · [`IndependentSeries.eventually_close`](../../LevyIntegration/Inhomogeneous/Series.lean#L19) · [`IndependentSeries.tendsto_ae`](../../LevyIntegration/Inhomogeneous/Series.lean#L44)

## [Inhomogeneous.Tail](../../LevyIntegration/Inhomogeneous/Tail.lean)

Independence of an infinite remainder from the past.

- **Results** · [`IndependentSeries.generated_le`](../../LevyIntegration/Inhomogeneous/Tail.lean#L24) · [`IndependentSeries.measurable_coord`](../../LevyIntegration/Inhomogeneous/Tail.lean#L28) · [`IndependentSeries.measurable_before`](../../LevyIntegration/Inhomogeneous/Tail.lean#L33) · [`IndependentSeries.measurable_after`](../../LevyIntegration/Inhomogeneous/Tail.lean#L38) · [`IndependentSeries.remainder`](../../LevyIntegration/Inhomogeneous/Tail.lean#L43)
- **Definitions and types** · [`IndependentSeries.partialSum`](../../LevyIntegration/Inhomogeneous/Tail.lean#L19) · [`IndependentSeries.generated`](../../LevyIntegration/Inhomogeneous/Tail.lean#L21)

## [Inhomogeneous.Values](../../LevyIntegration/Inhomogeneous/Values.lean)

Random measure values on all windows of finite control.

- **Results** · [`LevyKernel.exists_value`](../../LevyIntegration/Inhomogeneous/Values.lean#L26) · [`LevyKernel.integral`](../../LevyIntegration/Inhomogeneous/Values.lean#L34) · [`LevyKernel.levy_khintchine`](../../LevyIntegration/Inhomogeneous/Values.lean#L38) · [`LevyKernel.value_independent`](../../LevyIntegration/Inhomogeneous/Values.lean#L48) · [`LevyKernel.countably_additive`](../../LevyIntegration/Inhomogeneous/Values.lean#L57)
- **Definitions and types** · [`LevyKernel.value`](../../LevyIntegration/Inhomogeneous/Values.lean#L32)

## [Inhomogeneous](../../LevyIntegration/Inhomogeneous.lean)

Independently scattered Lévy bases with varying local characteristics.


## [Kernel.Bounds](../../LevyIntegration/Kernel/Bounds.lean)

Pointwise bounds for the truncation correction.

- **Results** · [`Noise.KernelModel.kernel_meas`](../../LevyIntegration/Kernel/Bounds.lean#L26) · [`Noise.KernelModel.driftAt_zero`](../../LevyIntegration/Kernel/Bounds.lean#L30) · [`Noise.KernelModel.jumpRate_zero`](../../LevyIntegration/Kernel/Bounds.lean#L33) · [`Noise.KernelModel.rate_zero`](../../LevyIntegration/Kernel/Bounds.lean#L36) · [`Noise.KernelModel.rate_one`](../../LevyIntegration/Kernel/Bounds.lean#L39) · [`Noise.KernelModel.clip_scale`](../../LevyIntegration/Kernel/Bounds.lean#L43) · [`Noise.KernelModel.scaled_rate`](../../LevyIntegration/Kernel/Bounds.lean#L51) · [`Noise.KernelModel.scaled_mark_finite`](../../LevyIntegration/Kernel/Bounds.lean#L58) · [`Noise.KernelModel.jumpRate_finite`](../../LevyIntegration/Kernel/Bounds.lean#L67) · [`Noise.KernelModel.rate_finite`](../../LevyIntegration/Kernel/Bounds.lean#L71) · [`Noise.KernelModel.correction_integrable_of_levy`](../../LevyIntegration/Kernel/Bounds.lean#L76) · [`Noise.KernelModel.correction_integrable`](../../LevyIntegration/Kernel/Bounds.lean#L88) · [`Noise.KernelModel.correction_chain`](../../LevyIntegration/Kernel/Bounds.lean#L92) · [`Noise.KernelModel.driftAt_scale`](../../LevyIntegration/Kernel/Bounds.lean#L104)

## [Kernel.Bracket](../../LevyIntegration/Kernel/Bracket.lean)

One version of the continuous covariation for all horizons.

- **Results** · [`Noise.GaussianWhite.globalBracket_spec`](../../LevyIntegration/Kernel/Bracket.lean#L37) · [`Noise.GaussianWhite.globalBracket_represents`](../../LevyIntegration/Kernel/Bracket.lean#L55) · [`Noise.KernelModel.matrix_represents`](../../LevyIntegration/Kernel/Bracket.lean#L82)
- **Definitions and types** · [`Noise.GaussianWhite.globalBracket`](../../LevyIntegration/Kernel/Bracket.lean#L26) · [`Noise.KernelModel.matrix`](../../LevyIntegration/Kernel/Bracket.lean#L80)

## [Kernel.Characteristics](../../LevyIntegration/Kernel/Characteristics.lean)

Semimartingale characteristics with predictable drift, variance and jump kernel.

- **Results** · [`Noise.KernelModel.compensator_formula`](../../LevyIntegration/Kernel/Characteristics.lean#L32) · [`Noise.KernelModel.isJumpCompensator`](../../LevyIntegration/Kernel/Characteristics.lean#L39) · [`Noise.KernelModel.characteristics`](../../LevyIntegration/Kernel/Characteristics.lean#L47)
- **Definitions and types** · [`Noise.KernelModel.compensator`](../../LevyIntegration/Kernel/Characteristics.lean#L29)

## [Kernel.Convergence](../../LevyIntegration/Kernel/Convergence.lean)

Convergence of the characteristic at the two truncation boundaries.

- **Results** · [`Noise.KernelModel.cut_mono`](../../LevyIntegration/Kernel/Convergence.lean#L24) · [`Noise.KernelModel.rate_inward`](../../LevyIntegration/Kernel/Convergence.lean#L73) · [`Noise.KernelModel.rate_at_zero`](../../LevyIntegration/Kernel/Convergence.lean#L88) · [`Noise.KernelModel.Admissible.dominated`](../../LevyIntegration/Kernel/Convergence.lean#L101) · [`Noise.KernelModel.Admissible.cap_limit`](../../LevyIntegration/Kernel/Convergence.lean#L116) · [`Noise.KernelModel.cap_fatou`](../../LevyIntegration/Kernel/Convergence.lean#L129)
- **Private proofs** · [`Noise.KernelModel.rate_limit`](../../LevyIntegration/Kernel/Convergence.lean#L33)

## [Kernel.Criterion](../../LevyIntegration/Kernel/Criterion.lean)

Exact Daniell and process criteria with predictable coefficients.

- **Results** · [`Noise.KernelModel.infinite_le_error`](../../LevyIntegration/Kernel/Criterion.lean#L25) · [`Noise.KernelModel.admissible_of_daniell`](../../LevyIntegration/Kernel/Criterion.lean#L41) · [`Noise.KernelModel.daniell_integrable_iff`](../../LevyIntegration/Kernel/Criterion.lean#L50) · [`Noise.KernelModel.daniell_criterion`](../../LevyIntegration/Kernel/Criterion.lean#L54) · [`Noise.KernelModel.extension_iff`](../../LevyIntegration/Kernel/Criterion.lean#L59) · [`Noise.KernelModel.process_iff`](../../LevyIntegration/Kernel/Criterion.lean#L65) · [`Noise.KernelModel.local_iff`](../../LevyIntegration/Kernel/Criterion.lean#L70) · [`Noise.KernelModel.process_criterion`](../../LevyIntegration/Kernel/Criterion.lean#L74) · [`Noise.KernelModel.associativity`](../../LevyIntegration/Kernel/Criterion.lean#L82)

## [Kernel.Decomposition](../../LevyIntegration/Kernel/Decomposition.lean)

Canonical decomposition and local martingale properties for transformed marks.

- **Results** · [`Noise.KernelModel.drift_predictable_time`](../../LevyIntegration/Kernel/Decomposition.lean#L28) · [`Noise.KernelModel.drift_zero`](../../LevyIntegration/Kernel/Decomposition.lean#L34) · [`Noise.KernelModel.LocallyAdmissible.drift_variation`](../../LevyIntegration/Kernel/Decomposition.lean#L38) · [`Noise.KernelModel.IsProcess.truncated_split`](../../LevyIntegration/Kernel/Decomposition.lean#L54) · [`Noise.KernelModel.IsProcess.local_square`](../../LevyIntegration/Kernel/Decomposition.lean#L77) · [`Noise.KernelModel.IsProcess.decomposition`](../../LevyIntegration/Kernel/Decomposition.lean#L84)
- **Definitions and types** · [`Noise.KernelModel.truncated`](../../LevyIntegration/Kernel/Decomposition.lean#L51)

## [Kernel.Difference](../../LevyIntegration/Kernel/Difference.lean)

Subtraction and the compensating drift.

- **Results** · [`Noise.KernelModel.driftAt_sub`](../../LevyIntegration/Kernel/Difference.lean#L25) · [`Noise.KernelModel.drift_sub`](../../LevyIntegration/Kernel/Difference.lean#L42) · [`Noise.KernelModel.scaleMark_sub`](../../LevyIntegration/Kernel/Difference.lean#L48) · [`Noise.KernelModel.driftValue_meas`](../../LevyIntegration/Kernel/Difference.lean#L56) · [`Noise.KernelModel.difference`](../../LevyIntegration/Kernel/Difference.lean#L60) · [`Noise.KernelModel.Admissible.sub`](../../LevyIntegration/Kernel/Difference.lean#L84)
- **Definitions and types** · [`Noise.KernelModel.driftValue`](../../LevyIntegration/Kernel/Difference.lean#L53)

## [Kernel.Drift](../../LevyIntegration/Kernel/Drift.lean)

The continuous finite variation part of the kernel integral.

- **Results** · [`Noise.KernelModel.drift_upTo`](../../LevyIntegration/Kernel/Drift.lean#L30) · [`Noise.KernelModel.scaleMark_upTo`](../../LevyIntegration/Kernel/Drift.lean#L37) · [`Noise.KernelModel.drift_adapted`](../../LevyIntegration/Kernel/Drift.lean#L43) · [`Noise.KernelModel.drift_cumulative`](../../LevyIntegration/Kernel/Drift.lean#L52) · [`Noise.KernelModel.driftProcess_upTo`](../../LevyIntegration/Kernel/Drift.lean#L59) · [`Noise.KernelModel.LocallyAdmissible.drift_finite`](../../LevyIntegration/Kernel/Drift.lean#L64) · [`Noise.KernelModel.LocallyAdmissible.marks`](../../LevyIntegration/Kernel/Drift.lean#L68) · [`Noise.KernelModel.LocallyAdmissible.energy`](../../LevyIntegration/Kernel/Drift.lean#L73) · [`Noise.KernelModel.LocallyAdmissible.drift_continuous`](../../LevyIntegration/Kernel/Drift.lean#L78) · [`Noise.KernelModel.LocallyAdmissible.drift_gridBV`](../../LevyIntegration/Kernel/Drift.lean#L91)
- **Definitions and types** · [`Noise.KernelModel.driftProcess`](../../LevyIntegration/Kernel/Drift.lean#L27)

## [Kernel.Exponential](../../LevyIntegration/Kernel/Exponential.lean)

Doléans–Dade product and uniqueness for an arbitrary predictable kernel.

- **Results** · [`Noise.KernelModel.normalized_equation`](../../LevyIntegration/Kernel/Exponential.lean#L30) · [`Noise.KernelModel.IsProcess.doleansDade_equation`](../../LevyIntegration/Kernel/Exponential.lean#L43) · [`Noise.KernelModel.IsProcess.doleansDade_formula`](../../LevyIntegration/Kernel/Exponential.lean#L49) · [`Noise.KernelModel.SolvesExponential.unique`](../../LevyIntegration/Kernel/Exponential.lean#L67) · [`Noise.KernelModel.exists_unique_doleansDade`](../../LevyIntegration/Kernel/Exponential.lean#L74)
- **Definitions and types** · [`Noise.KernelModel.SolvesExponential`](../../LevyIntegration/Kernel/Exponential.lean#L26) · [`Noise.KernelModel.doleansDade`](../../LevyIntegration/Kernel/Exponential.lean#L40)

## [Kernel.Extension](../../LevyIntegration/Kernel/Extension.lean)

Exact criterion with no uniform bounds on the coefficient kernel.

- **Results** · [`Noise.KernelModel.Extension.integrable`](../../LevyIntegration/Kernel/Extension.lean#L37) · [`Noise.KernelModel.IsIntegral.full_extension`](../../LevyIntegration/Kernel/Extension.lean#L41) · [`Noise.KernelModel.closed`](../../LevyIntegration/Kernel/Extension.lean#L45) · [`Noise.KernelModel.full_integrable_iff`](../../LevyIntegration/Kernel/Extension.lean#L56) · [`Noise.KernelModel.full_extension_iff`](../../LevyIntegration/Kernel/Extension.lean#L65) · [`Noise.KernelModel.full_daniell_criterion`](../../LevyIntegration/Kernel/Extension.lean#L73) · [`Noise.KernelModel.full_associativity`](../../LevyIntegration/Kernel/Extension.lean#L79)
- **Definitions and types** · [`Noise.KernelModel.Test`](../../LevyIntegration/Kernel/Extension.lean#L26) · [`Noise.KernelModel.DaniellIntegrable`](../../LevyIntegration/Kernel/Extension.lean#L28) · [`Noise.KernelModel.Extension`](../../LevyIntegration/Kernel/Extension.lean#L32)

## [Kernel.Grid](../../LevyIntegration/Kernel/Grid.lean)

Identification of the continuous and jump contributions to quadratic variation.

- **Results** · [`Noise.KernelModel.LocallyAdmissible.continuous_grid`](../../LevyIntegration/Kernel/Grid.lean#L27) · [`Noise.KernelModel.IsProcess.gridVariation`](../../LevyIntegration/Kernel/Grid.lean#L50)
- **Definitions and types** · [`Noise.KernelModel.quadraticVariation`](../../LevyIntegration/Kernel/Grid.lean#L24)

## [Kernel.Integral](../../LevyIntegration/Kernel/Integral.lean)

Lévy–Itô integral with varying predictable coefficients.

- **Results** · [`Noise.KernelModel.exists_integral`](../../LevyIntegration/Kernel/Integral.lean#L33) · [`Noise.KernelModel.IsIntegral.congr`](../../LevyIntegration/Kernel/Integral.lean#L40) · [`Noise.KernelModel.IsIntegral.measurable`](../../LevyIntegration/Kernel/Integral.lean#L45) · [`Noise.KernelModel.IsIntegral.agree`](../../LevyIntegration/Kernel/Integral.lean#L50) · [`Noise.KernelModel.IsIntegral.unique`](../../LevyIntegration/Kernel/Integral.lean#L59) · [`Noise.KernelModel.IsIntegral.sub`](../../LevyIntegration/Kernel/Integral.lean#L62) · [`Noise.KernelModel.local_rule`](../../LevyIntegration/Kernel/Integral.lean#L83)
- **Definitions and types** · [`Noise.KernelModel.IsIntegral`](../../LevyIntegration/Kernel/Integral.lean#L27) · [`Noise.KernelModel.rule`](../../LevyIntegration/Kernel/Integral.lean#L76)

## [Kernel.Ito](../../LevyIntegration/Kernel/Ito.lean)

Jacod–Shiryaev formula with arbitrary predictable coefficients.

- **Results** · [`Noise.KernelModel.gradient_admissible`](../../LevyIntegration/Kernel/Ito.lean#L31) · [`Noise.KernelModel.ito_process`](../../LevyIntegration/Kernel/Ito.lean#L42) · [`Noise.KernelModel.exists_ito_process`](../../LevyIntegration/Kernel/Ito.lean#L61) · [`Noise.KernelModel.ito_of_fields`](../../LevyIntegration/Kernel/Ito.lean#L75)
- **Definitions and types** · [`Noise.KernelModel.covariationDensity`](../../LevyIntegration/Kernel/Ito.lean#L28)

## [Kernel.Laws](../../LevyIntegration/Kernel/Laws.lean)

Stochastic integral laws without any uniform assumption on windows.

- **Results** · [`Noise.KernelModel.normalized_local`](../../LevyIntegration/Kernel/Laws.lean#L24) · [`Noise.KernelModel.laws`](../../LevyIntegration/Kernel/Laws.lean#L30) · [`Noise.KernelModel.IsIntegral.add`](../../LevyIntegration/Kernel/Laws.lean#L69) · [`Noise.KernelModel.IsIntegral.smul`](../../LevyIntegration/Kernel/Laws.lean#L72) · [`Noise.KernelModel.IsProcess.add`](../../LevyIntegration/Kernel/Laws.lean#L75) · [`Noise.KernelModel.IsProcess.cadlag`](../../LevyIntegration/Kernel/Laws.lean#L85) · [`Noise.KernelModel.stopAt_div`](../../LevyIntegration/Kernel/Laws.lean#L91) · [`Noise.KernelModel.full_process_criterion`](../../LevyIntegration/Kernel/Laws.lean#L97) · [`Noise.KernelModel.IsProcess.stoppedValue`](../../LevyIntegration/Kernel/Laws.lean#L105)

## [Kernel.Lower](../../LevyIntegration/Kernel/Lower.lean)

Two-sided characteristic estimates for the Daniell mean.

- **Results** · [`Noise.KernelModel.cap_split`](../../LevyIntegration/Kernel/Lower.lean#L35) · [`Noise.KernelModel.reverseBound_mono`](../../LevyIntegration/Kernel/Lower.lean#L49) · [`Noise.KernelModel.reverseBound_limit`](../../LevyIntegration/Kernel/Lower.lean#L56) · [`Noise.KernelModel.simple_cap_le`](../../LevyIntegration/Kernel/Lower.lean#L64) · [`Noise.KernelModel.cap_le`](../../LevyIntegration/Kernel/Lower.lean#L71) · [`Noise.KernelModel.mean_tendsto_iff`](../../LevyIntegration/Kernel/Lower.lean#L78)
- **Definitions and types** · [`Noise.KernelModel.reverseBound`](../../LevyIntegration/Kernel/Lower.lean#L46)
- **Private proofs** · [`Noise.KernelModel.cap_sum`](../../LevyIntegration/Kernel/Lower.lean#L24)

## [Kernel.Matrix](../../LevyIntegration/Kernel/Matrix.lean)

Raw matrix covariation with a predictable diffusion density.

- **Results** · [`Noise.KernelModel.continuousBracket_spec`](../../LevyIntegration/Kernel/Matrix.lean#L30) · [`Noise.KernelModel.total_polarization`](../../LevyIntegration/Kernel/Matrix.lean#L38) · [`Noise.KernelModel.polarizedClock`](../../LevyIntegration/Kernel/Matrix.lean#L54) · [`Noise.KernelModel.rawCovariation`](../../LevyIntegration/Kernel/Matrix.lean#L67)
- **Definitions and types** · [`Noise.KernelModel.continuousBracket`](../../LevyIntegration/Kernel/Matrix.lean#L27)

## [Kernel.Maximal](../../LevyIntegration/Kernel/Maximal.lean)

Stopped processes and maximal bounds for predictable Lévy kernels.

- **Results** · [`Noise.KernelModel.IsProcess.sub`](../../LevyIntegration/Kernel/Maximal.lean#L27) · [`Noise.KernelModel.IsProcess.stopped`](../../LevyIntegration/Kernel/Maximal.lean#L33) · [`Noise.KernelModel.IsProcess.maximal`](../../LevyIntegration/Kernel/Maximal.lean#L40) · [`Noise.KernelModel.IsProcess.ucp`](../../LevyIntegration/Kernel/Maximal.lean#L51) · [`Noise.KernelModel.IsProcess.ucp_of_cap`](../../LevyIntegration/Kernel/Maximal.lean#L64)

## [Kernel.Mean](../../LevyIntegration/Kernel/Mean.lean)

Daniell mean on the original admissible simple tests.

- **Results** · [`Noise.KernelModel.mean_eq_rule`](../../LevyIntegration/Kernel/Mean.lean#L31) · [`Noise.KernelModel.cap_le_mean`](../../LevyIntegration/Kernel/Mean.lean#L34) · [`Noise.KernelModel.IsIntegral.simple_limit`](../../LevyIntegration/Kernel/Mean.lean#L39) · [`Noise.KernelModel.IsIntegral.mean_bound`](../../LevyIntegration/Kernel/Mean.lean#L50) · [`Noise.KernelModel.weighted_mean`](../../LevyIntegration/Kernel/Mean.lean#L64) · [`Noise.KernelModel.normalized_mean`](../../LevyIntegration/Kernel/Mean.lean#L76) · [`Noise.KernelModel.mean_iff_cap`](../../LevyIntegration/Kernel/Mean.lean#L81)
- **Definitions and types** · [`Noise.KernelModel.mean`](../../LevyIntegration/Kernel/Mean.lean#L27)

## [Kernel.Model](../../LevyIntegration/Kernel/Model.lean)

Predictable coefficients and mark transformations on a common noise space.

- **Results** · [`Noise.RealPredictable.scaleMark`](../../LevyIntegration/Kernel/Model.lean#L26) · [`Noise.RealPredictable.integral_marks`](../../LevyIntegration/Kernel/Model.lean#L31) · [`Noise.KernelModel.drift_predictable`](../../LevyIntegration/Kernel/Model.lean#L87) · [`Noise.KernelModel.rate_meas`](../../LevyIntegration/Kernel/Model.lean#L92) · [`Noise.KernelModel.mass_meas`](../../LevyIntegration/Kernel/Model.lean#L98) · [`Noise.KernelModel.mass_split`](../../LevyIntegration/Kernel/Model.lean#L101) · [`Noise.KernelModel.mass_finite_iff`](../../LevyIntegration/Kernel/Model.lean#L114) · [`Noise.KernelModel.admissible_iff`](../../LevyIntegration/Kernel/Model.lean#L122)
- **Definitions and types** · [`Noise.scaleMark`](../../LevyIntegration/Kernel/Model.lean#L23) · [`Noise.KernelModel`](../../LevyIntegration/Kernel/Model.lean#L45) · [`Noise.KernelModel.driftAt`](../../LevyIntegration/Kernel/Model.lean#L59) · [`Noise.KernelModel.jumpRate`](../../LevyIntegration/Kernel/Model.lean#L62) · [`Noise.KernelModel.rate`](../../LevyIntegration/Kernel/Model.lean#L65) · [`Noise.KernelModel.drift`](../../LevyIntegration/Kernel/Model.lean#L68) · [`Noise.KernelModel.mass`](../../LevyIntegration/Kernel/Model.lean#L70) · [`Noise.KernelModel.cap`](../../LevyIntegration/Kernel/Model.lean#L73) · [`Noise.KernelModel.Admissible`](../../LevyIntegration/Kernel/Model.lean#L75) · [`Noise.KernelModel.LocallyAdmissible`](../../LevyIntegration/Kernel/Model.lean#L78) · [`Noise.KernelModel.FiniteWindows`](../../LevyIntegration/Kernel/Model.lean#L83)

## [Kernel.Normalization](../../LevyIntegration/Kernel/Normalization.lean)

Predictable normalization of arbitrary locally finite mark kernels.

- **Results** · [`Noise.KernelModel.rate_predictable`](../../LevyIntegration/Kernel/Normalization.lean#L24) · [`Noise.KernelModel.exists_normalizer`](../../LevyIntegration/Kernel/Normalization.lean#L46) · [`Noise.KernelModel.normalizer_pred`](../../LevyIntegration/Kernel/Normalization.lean#L69) · [`Noise.KernelModel.normalizer_pos`](../../LevyIntegration/Kernel/Normalization.lean#L72) · [`Noise.KernelModel.normalizer_le`](../../LevyIntegration/Kernel/Normalization.lean#L75) · [`Noise.KernelModel.normalized_finite`](../../LevyIntegration/Kernel/Normalization.lean#L80) · [`Noise.KernelModel.normalized_regular`](../../LevyIntegration/Kernel/Normalization.lean#L89) · [`Noise.KernelModel.cancel_normalizer`](../../LevyIntegration/Kernel/Normalization.lean#L92) · [`Noise.KernelModel.cancel_normalizer'`](../../LevyIntegration/Kernel/Normalization.lean#L97) · [`Noise.KernelModel.normalized_mass`](../../LevyIntegration/Kernel/Normalization.lean#L102) · [`Noise.KernelModel.normalized_criterion`](../../LevyIntegration/Kernel/Normalization.lean#L106) · [`Noise.KernelModel.normalized_integral`](../../LevyIntegration/Kernel/Normalization.lean#L112) · [`Noise.KernelModel.normalized_process`](../../LevyIntegration/Kernel/Normalization.lean#L121)
- **Definitions and types** · [`Noise.KernelModel.normalizer`](../../LevyIntegration/Kernel/Normalization.lean#L67) · [`Noise.KernelModel.normalized`](../../LevyIntegration/Kernel/Normalization.lean#L78) · [`Noise.KernelModel.normalizedRule`](../../LevyIntegration/Kernel/Normalization.lean#L87)
- **Private proofs** · [`Noise.KernelModel.pred_find`](../../LevyIntegration/Kernel/Normalization.lean#L36)

## [Kernel.Orientation](../../LevyIntegration/Kernel/Orientation.lean)

A predictable sign test for total drift variation.

- **Results** · [`Noise.KernelModel.orient_abs`](../../LevyIntegration/Kernel/Orientation.lean#L27) · [`Noise.KernelModel.orient_simple`](../../LevyIntegration/Kernel/Orientation.lean#L30) · [`Noise.KernelModel.driftAt_neg`](../../LevyIntegration/Kernel/Orientation.lean#L47) · [`Noise.KernelModel.drift_orient`](../../LevyIntegration/Kernel/Orientation.lean#L57) · [`Noise.KernelModel.driftCap_eq`](../../LevyIntegration/Kernel/Orientation.lean#L68) · [`Noise.KernelModel.VariationBound.drift`](../../LevyIntegration/Kernel/Orientation.lean#L75) · [`Noise.KernelModel.cap_drift`](../../LevyIntegration/Kernel/Orientation.lean#L98)
- **Definitions and types** · [`Noise.KernelModel.orient`](../../LevyIntegration/Kernel/Orientation.lean#L24) · [`Noise.KernelModel.driftCap`](../../LevyIntegration/Kernel/Orientation.lean#L65)

## [Kernel.Process](../../LevyIntegration/Kernel/Process.lean)

Construction of the kernel integral process and regularity of the simple rule.

- **Results** · [`Noise.KernelModel.IsProcess.locally`](../../LevyIntegration/Kernel/Process.lean#L29) · [`Noise.KernelModel.IsProcess.unique`](../../LevyIntegration/Kernel/Process.lean#L32) · [`Noise.KernelModel.IsProcess.indistinguishable`](../../LevyIntegration/Kernel/Process.lean#L35) · [`Noise.KernelModel.LocallyAdmissible.components`](../../LevyIntegration/Kernel/Process.lean#L40) · [`Noise.KernelModel.LocallyAdmissible.exists_cadlag`](../../LevyIntegration/Kernel/Process.lean#L58) · [`Noise.KernelModel.IsProcess.adapted`](../../LevyIntegration/Kernel/Process.lean#L65) · [`Noise.KernelModel.IsProcess.jumps`](../../LevyIntegration/Kernel/Process.lean#L72) · [`Noise.KernelModel.regular`](../../LevyIntegration/Kernel/Process.lean#L85)
- **Definitions and types** · [`Noise.KernelModel.IsProcess`](../../LevyIntegration/Kernel/Process.lean#L25)

## [Kernel.Reweight](../../LevyIntegration/Kernel/Reweight.lean)

Associativity with any predictable weight on the underlying kernel.

- **Results** · [`Noise.KernelModel.weighted_drift`](../../LevyIntegration/Kernel/Reweight.lean#L36) · [`Noise.KernelModel.weighted_rate`](../../LevyIntegration/Kernel/Reweight.lean#L41) · [`Noise.KernelModel.weighted_mass`](../../LevyIntegration/Kernel/Reweight.lean#L51) · [`Noise.KernelModel.weighted_admissible`](../../LevyIntegration/Kernel/Reweight.lean#L56) · [`Noise.KernelModel.weighted_integral`](../../LevyIntegration/Kernel/Reweight.lean#L59) · [`Noise.KernelModel.weighted_process`](../../LevyIntegration/Kernel/Reweight.lean#L83)
- **Definitions and types** · [`Noise.KernelModel.weighted`](../../LevyIntegration/Kernel/Reweight.lean#L26)

## [Kernel.Scalar](../../LevyIntegration/Kernel/Scalar.lean)

Small scalar multiples characterize integrability for arbitrary Lévy kernels.

- **Results** · [`Noise.KernelModel.admissible_iff_scaling`](../../LevyIntegration/Kernel/Scalar.lean#L25) · [`Noise.KernelModel.scaling_iff`](../../LevyIntegration/Kernel/Scalar.lean#L31)

## [Kernel.Scaling](../../LevyIntegration/Kernel/Scaling.lean)

Solidity of the characteristic domain.

- **Results** · [`Noise.KernelModel.scaleBound_finite`](../../LevyIntegration/Kernel/Scaling.lean#L26) · [`Noise.KernelModel.rate_scale`](../../LevyIntegration/Kernel/Scaling.lean#L30) · [`Noise.KernelModel.rate_mono`](../../LevyIntegration/Kernel/Scaling.lean#L59) · [`Noise.KernelModel.mass_mono`](../../LevyIntegration/Kernel/Scaling.lean#L69) · [`Noise.KernelModel.Admissible.mono`](../../LevyIntegration/Kernel/Scaling.lean#L75) · [`Noise.KernelModel.Admissible.locally`](../../LevyIntegration/Kernel/Scaling.lean#L79) · [`Noise.KernelModel.FiniteWindows.simple`](../../LevyIntegration/Kernel/Scaling.lean#L82)
- **Definitions and types** · [`Noise.KernelModel.scaleBound`](../../LevyIntegration/Kernel/Scaling.lean#L24)

## [Kernel.Separation](../../LevyIntegration/Kernel/Separation.lean)

Recovering the Gaussian energy and clipped jump intensity from simple tests.

- **Results** · [`Noise.KernelModel.markVariation_at`](../../LevyIntegration/Kernel/Separation.lean#L25) · [`Noise.KernelModel.variation_of_simple`](../../LevyIntegration/Kernel/Separation.lean#L38) · [`Noise.KernelModel.VariationBound.gaussian`](../../LevyIntegration/Kernel/Separation.lean#L45) · [`Noise.KernelModel.cap_gaussian`](../../LevyIntegration/Kernel/Separation.lean#L59) · [`Noise.KernelModel.markCap_le_of_upTo`](../../LevyIntegration/Kernel/Separation.lean#L63) · [`Noise.KernelModel.VariationBound.jump`](../../LevyIntegration/Kernel/Separation.lean#L90) · [`Noise.KernelModel.cap_jump`](../../LevyIntegration/Kernel/Separation.lean#L105)
- **Definitions and types** · [`Noise.KernelModel.VariationBound`](../../LevyIntegration/Kernel/Separation.lean#L34)

## [Kernel.Series](../../LevyIntegration/Kernel/Series.lean)

Products of actual jumps and the polarized mark sums.

- **Results** · [`Noise.KernelModel.mark_square`](../../LevyIntegration/Kernel/Series.lean#L26) · [`Noise.KernelModel.jumpCross_hasSum`](../../LevyIntegration/Kernel/Series.lean#L48) · [`Noise.KernelModel.vectorPath_jumps`](../../LevyIntegration/Kernel/Series.lean#L64) · [`Noise.KernelModel.jumpCross_interval`](../../LevyIntegration/Kernel/Series.lean#L80)
- **Definitions and types** · [`Noise.KernelModel.jumpCross`](../../LevyIntegration/Kernel/Series.lean#L44)

## [Kernel.Sets](../../LevyIntegration/Kernel/Sets.lean)

Countable additivity on disjoint predictable restrictions.

- **Results** · [`Noise.KernelModel.indicator_div`](../../LevyIntegration/Kernel/Sets.lean#L25) · [`Noise.KernelModel.IsIntegral.countably_additive`](../../LevyIntegration/Kernel/Sets.lean#L31)

## [Kernel.Specialization](../../LevyIntegration/Kernel/Specialization.lean)

Recovery of the homogeneous mixed basis, including its Daniell mean.

- **Results** · [`Noise.KernelModel.finiteWindows_of_bound`](../../LevyIntegration/Kernel/Specialization.lean#L22) · [`Noise.MarkedJump.to_levy`](../../LevyIntegration/Kernel/Specialization.lean#L30) · [`Noise.MixedBasis.kernel_rate`](../../LevyIntegration/Kernel/Specialization.lean#L63) · [`Noise.MixedBasis.kernel_finiteWindows`](../../LevyIntegration/Kernel/Specialization.lean#L66) · [`Noise.MixedBasis.kernel_admissible_iff`](../../LevyIntegration/Kernel/Specialization.lean#L72) · [`Noise.MixedBasis.of_kernel`](../../LevyIntegration/Kernel/Specialization.lean#L74) · [`Noise.MixedBasis.kernel_integral_iff`](../../LevyIntegration/Kernel/Specialization.lean#L80) · [`Noise.MixedBasis.kernel_process_iff`](../../LevyIntegration/Kernel/Specialization.lean#L85) · [`Noise.MixedBasis.kernel_mean`](../../LevyIntegration/Kernel/Specialization.lean#L90)
- **Definitions and types** · [`Noise.MixedBasis.kernelModel`](../../LevyIntegration/Kernel/Specialization.lean#L51)

## [Kernel.Upper](../../LevyIntegration/Kernel/Upper.lean)

Bounding the full simple-test supremum by the capped characteristic.

- **Results** · [`Noise.KernelModel.jumpBound_mono`](../../LevyIntegration/Kernel/Upper.lean#L29) · [`Noise.KernelModel.valueBound_mono`](../../LevyIntegration/Kernel/Upper.lean#L32) · [`Noise.KernelModel.jumpBound_limit`](../../LevyIntegration/Kernel/Upper.lean#L35) · [`Noise.KernelModel.valueBound_limit`](../../LevyIntegration/Kernel/Upper.lean#L41) · [`Noise.KernelModel.cap_mono`](../../LevyIntegration/Kernel/Upper.lean#L45) · [`Noise.KernelModel.drift_bound`](../../LevyIntegration/Kernel/Upper.lean#L53) · [`Noise.KernelModel.jump_bound`](../../LevyIntegration/Kernel/Upper.lean#L59) · [`Noise.KernelModel.diffusion_bound`](../../LevyIntegration/Kernel/Upper.lean#L65) · [`Noise.KernelModel.IsIntegral.bound`](../../LevyIntegration/Kernel/Upper.lean#L71) · [`Noise.KernelModel.mean_le`](../../LevyIntegration/Kernel/Upper.lean#L87) · [`Noise.KernelModel.mean_limit`](../../LevyIntegration/Kernel/Upper.lean#L93) · [`Noise.KernelModel.continuous`](../../LevyIntegration/Kernel/Upper.lean#L101) · [`Noise.KernelModel.IsIntegral.tendsto_of_cap`](../../LevyIntegration/Kernel/Upper.lean#L105) · [`Noise.KernelModel.IsIntegral.extension`](../../LevyIntegration/Kernel/Upper.lean#L118) · [`Noise.KernelModel.Admissible.integrable`](../../LevyIntegration/Kernel/Upper.lean#L129)
- **Definitions and types** · [`Noise.KernelModel.jumpBound`](../../LevyIntegration/Kernel/Upper.lean#L25) · [`Noise.KernelModel.valueBound`](../../LevyIntegration/Kernel/Upper.lean#L27)

## [Kernel](../../LevyIntegration/Kernel.lean)

Space–time integration with predictable drift, diffusion and mark transformations.


## [Randomization.Characteristics](../../LevyIntegration/Randomization/Characteristics.lean)

Drift, continuous bracket and compensator in terms of the supplied measures.

- **Results** · [`LocalTriplet.compensator_formula`](../../LevyIntegration/Randomization/Characteristics.lean#L30) · [`LocalTriplet.predictable_characteristics`](../../LevyIntegration/Randomization/Characteristics.lean#L46)

## [Randomization.Deterministic](../../LevyIntegration/Randomization/Deterministic.lean)

The Lévy basis built from local triplets.

- **Results** · [`LocalTriplet.kernel_corrected`](../../LevyIntegration/Randomization/Deterministic.lean#L37) · [`LocalTriplet.kernel_rate`](../../LevyIntegration/Randomization/Deterministic.lean#L40) · [`LocalTriplet.kernel_exponent`](../../LevyIntegration/Randomization/Deterministic.lean#L44) · [`LocalTriplet.model_rate`](../../LevyIntegration/Randomization/Deterministic.lean#L50) · [`LocalTriplet.daniell_criterion`](../../LevyIntegration/Randomization/Deterministic.lean#L56) · [`LocalTriplet.process_criterion`](../../LevyIntegration/Randomization/Deterministic.lean#L62) · [`LocalTriplet.integrated_charFun`](../../LevyIntegration/Randomization/Deterministic.lean#L71)
- **Definitions and types** · [`LocalTriplet.noise`](../../LevyIntegration/Randomization/Deterministic.lean#L25) · [`LocalTriplet.white`](../../LevyIntegration/Randomization/Deterministic.lean#L26) · [`LocalTriplet.kernel`](../../LevyIntegration/Randomization/Deterministic.lean#L28) · [`LocalTriplet.model`](../../LevyIntegration/Randomization/Deterministic.lean#L47)

## [Randomization.Image](../../LevyIntegration/Randomization/Image.lean)

Kernels defined by measurable mark transformations.

- **Results** · [`JumpKernel.lintegral_image`](../../LevyIntegration/Randomization/Image.lean#L23) · [`JumpKernel.integral_image`](../../LevyIntegration/Randomization/Image.lean#L33)
- **Definitions and types** · [`JumpKernel.imageMeasure`](../../LevyIntegration/Randomization/Image.lean#L43) · [`JumpKernel.ofMark`](../../LevyIntegration/Randomization/Image.lean#L56)

## [Randomization.Layers](../../LevyIntegration/Randomization/Layers.lean)

Decomposing a measurable family of Lévy measures into probability kernels.

- **Results** · [`JumpKernel.level_measurable`](../../LevyIntegration/Randomization/Layers.lean#L32) · [`JumpKernel.levels_cover`](../../LevyIntegration/Randomization/Layers.lean#L35) · [`JumpKernel.layer_finite`](../../LevyIntegration/Randomization/Layers.lean#L50) · [`JumpKernel.sum_layers`](../../LevyIntegration/Randomization/Layers.lean#L58) · [`JumpKernel.sum_blocks`](../../LevyIntegration/Randomization/Layers.lean#L73)
- **Definitions and types** · [`JumpKernel`](../../LevyIntegration/Randomization/Layers.lean#L21) · [`JumpKernel.level`](../../LevyIntegration/Randomization/Layers.lean#L30) · [`JumpKernel.layer`](../../LevyIntegration/Randomization/Layers.lean#L48) · [`JumpKernel.unitBlock`](../../LevyIntegration/Randomization/Layers.lean#L68)
- **Instances** · [`JumpKernel.instIsMarkovKernelRealUnitBlock`](../../LevyIntegration/Randomization/Layers.lean#L70) · [`JumpKernel.sFinite`](../../LevyIntegration/Randomization/Layers.lean#L77) · [`JumpKernel.sigmaFinite`](../../LevyIntegration/Randomization/Layers.lean#L87)

## [Randomization.Predictable](../../LevyIntegration/Randomization/Predictable.lean)

Local triplets parameterized by predictable data.

- **Results** · [`Noise.predictableSpace_iff`](../../LevyIntegration/Randomization/Predictable.lean#L32) · [`Noise.predictable_iff_measurable`](../../LevyIntegration/Randomization/Predictable.lean#L39) · [`Noise.predictable_mark_of_measurable`](../../LevyIntegration/Randomization/Predictable.lean#L42) · [`LocalTriplet.predictable_corrected`](../../LevyIntegration/Randomization/Predictable.lean#L70) · [`LocalTriplet.predictable_rate`](../../LevyIntegration/Randomization/Predictable.lean#L75) · [`LocalTriplet.predictable_daniell_criterion`](../../LevyIntegration/Randomization/Predictable.lean#L80) · [`LocalTriplet.predictable_process_criterion`](../../LevyIntegration/Randomization/Predictable.lean#L86)
- **Definitions and types** · [`Noise.predictableSpace`](../../LevyIntegration/Randomization/Predictable.lean#L27) · [`LocalTriplet.predictableModel`](../../LevyIntegration/Randomization/Predictable.lean#L57)

## [Randomization.Realization](../../LevyIntegration/Randomization/Realization.lean)

Realization on a universal reference measure, up to discarded zero marks.

- **Results** · [`JumpKernel.draw_measurable`](../../LevyIntegration/Randomization/Realization.lean#L25) · [`JumpKernel.draw_map`](../../LevyIntegration/Randomization/Realization.lean#L28) · [`JumpKernel.sample_measurable`](../../LevyIntegration/Randomization/Realization.lean#L36) · [`JumpKernel.sample_measurable_at`](../../LevyIntegration/Randomization/Realization.lean#L43) · [`JumpKernel.sample_encode`](../../LevyIntegration/Randomization/Realization.lean#L46) · [`JumpKernel.sample_apply`](../../LevyIntegration/Randomization/Realization.lean#L50) · [`JumpKernel.sample_law`](../../LevyIntegration/Randomization/Realization.lean#L60) · [`JumpKernel.sample_lintegral`](../../LevyIntegration/Randomization/Realization.lean#L68) · [`JumpKernel.sample_integral`](../../LevyIntegration/Randomization/Realization.lean#L73) · [`JumpKernel.sample_levy`](../../LevyIntegration/Randomization/Realization.lean#L80)
- **Definitions and types** · [`JumpKernel.draw`](../../LevyIntegration/Randomization/Realization.lean#L23) · [`JumpKernel.sample`](../../LevyIntegration/Randomization/Realization.lean#L33)
- **Private proofs** · [`JumpKernel.curry_measurable`](../../LevyIntegration/Randomization/Realization.lean#L39)

## [Randomization.Reference](../../LevyIntegration/Randomization/Reference.lean)

A single Lévy measure carrying countably many uniform samples.

- **Results** · [`Randomization.encode_measurable`](../../LevyIntegration/Randomization/Reference.lean#L24) · [`Randomization.encode_positive`](../../LevyIntegration/Randomization/Reference.lean#L28) · [`Randomization.encode_lt`](../../LevyIntegration/Randomization/Reference.lean#L33) · [`Randomization.encode_embedding`](../../LevyIntegration/Randomization/Reference.lean#L42) · [`Randomization.reference_apply`](../../LevyIntegration/Randomization/Reference.lean#L57) · [`Randomization.reference_zero`](../../LevyIntegration/Randomization/Reference.lean#L62) · [`Randomization.block_bound`](../../LevyIntegration/Randomization/Reference.lean#L66) · [`Randomization.reference_levy`](../../LevyIntegration/Randomization/Reference.lean#L78)
- **Definitions and types** · [`Randomization.encode`](../../LevyIntegration/Randomization/Reference.lean#L22) · [`Randomization.reference`](../../LevyIntegration/Randomization/Reference.lean#L54) · [`Randomization.driver`](../../LevyIntegration/Randomization/Reference.lean#L90)
- **Instances** · [`Randomization.instSigmaFiniteRealReference`](../../LevyIntegration/Randomization/Reference.lean#L92)

## [Randomization.Scaling](../../LevyIntegration/Randomization/Scaling.lean)

Scaling a Lévy kernel, including the zero multiplier.

- **Results** · [`JumpKernel.scaleMark_measurable`](../../LevyIntegration/Randomization/Scaling.lean#L30) · [`JumpKernel.scaleMark_at`](../../LevyIntegration/Randomization/Scaling.lean#L33) · [`JumpKernel.scaled_lintegral`](../../LevyIntegration/Randomization/Scaling.lean#L40) · [`JumpKernel.scaled_integral`](../../LevyIntegration/Randomization/Scaling.lean#L46) · [`JumpKernel.scaled_law`](../../LevyIntegration/Randomization/Scaling.lean#L54) · [`JumpKernel.scaled_zero`](../../LevyIntegration/Randomization/Scaling.lean#L68)
- **Definitions and types** · [`JumpKernel.scaleMark`](../../LevyIntegration/Randomization/Scaling.lean#L24) · [`JumpKernel.scaled`](../../LevyIntegration/Randomization/Scaling.lean#L36)
- **Private proofs** · [`JumpKernel.scale_measurable`](../../LevyIntegration/Randomization/Scaling.lean#L26)

## [Randomization.Splitting](../../LevyIntegration/Randomization/Splitting.lean)

Split a pointwise finite kernel into unit blocks.

- **Results** · [`Randomization.count_measurable`](../../LevyIntegration/Randomization/Splitting.lean#L26) · [`Randomization.count_bound`](../../LevyIntegration/Randomization/Splitting.lean#L29) · [`Randomization.weight_measurable`](../../LevyIntegration/Randomization/Splitting.lean#L37) · [`Randomization.block_markov`](../../LevyIntegration/Randomization/Splitting.lean#L50) · [`Randomization.block_sum`](../../LevyIntegration/Randomization/Splitting.lean#L60) · [`Randomization.unitBlock_markov`](../../LevyIntegration/Randomization/Splitting.lean#L77) · [`Randomization.sum_unitBlock`](../../LevyIntegration/Randomization/Splitting.lean#L80) · [`Randomization.combine_measurable`](../../LevyIntegration/Randomization/Splitting.lean#L90)
- **Definitions and types** · [`Randomization.count`](../../LevyIntegration/Randomization/Splitting.lean#L24) · [`Randomization.weight`](../../LevyIntegration/Randomization/Splitting.lean#L34) · [`Randomization.block`](../../LevyIntegration/Randomization/Splitting.lean#L41) · [`Randomization.unitBlock`](../../LevyIntegration/Randomization/Splitting.lean#L74)

## [Randomization.Triplet](../../LevyIntegration/Randomization/Triplet.lean)

Local characteristics specified directly by a kernel of Lévy measures.

- **Results** · [`LocalTriplet.corrected_eq`](../../LevyIntegration/Randomization/Triplet.lean#L44) · [`LocalTriplet.rate_eq`](../../LevyIntegration/Randomization/Triplet.lean#L51) · [`LocalTriplet.exponent_eq`](../../LevyIntegration/Randomization/Triplet.lean#L57) · [`LocalTriplet.rate_zero`](../../LevyIntegration/Randomization/Triplet.lean#L62) · [`LocalTriplet.rate_one`](../../LevyIntegration/Randomization/Triplet.lean#L64) · [`LocalTriplet.exponent_zero`](../../LevyIntegration/Randomization/Triplet.lean#L68) · [`LocalTriplet.rate_finite`](../../LevyIntegration/Randomization/Triplet.lean#L71) · [`LocalTriplet.corrected_measurable`](../../LevyIntegration/Randomization/Triplet.lean#L78) · [`LocalTriplet.rate_measurable`](../../LevyIntegration/Randomization/Triplet.lean#L86) · [`LocalTriplet.exponent_measurable`](../../LevyIntegration/Randomization/Triplet.lean#L93)
- **Definitions and types** · [`LocalTriplet`](../../LevyIntegration/Randomization/Triplet.lean#L23) · [`LocalTriplet.corrected`](../../LevyIntegration/Randomization/Triplet.lean#L34) · [`LocalTriplet.rate`](../../LevyIntegration/Randomization/Triplet.lean#L37) · [`LocalTriplet.exponent`](../../LevyIntegration/Randomization/Triplet.lean#L40)
- **Private definitions** · [`LocalTriplet.lifted`](../../LevyIntegration/Randomization/Triplet.lean#L76)

## [Randomization.Weighted](../../LevyIntegration/Randomization/Weighted.lean)

Predictable weights and the change of truncation.

- **Results** · [`LocalTriplet.weighted_corrected`](../../LevyIntegration/Randomization/Weighted.lean#L33) · [`LocalTriplet.weighted_rate`](../../LevyIntegration/Randomization/Weighted.lean#L44) · [`LocalTriplet.weighted_exponent`](../../LevyIntegration/Randomization/Weighted.lean#L53)
- **Definitions and types** · [`LocalTriplet.weighted`](../../LevyIntegration/Randomization/Weighted.lean#L26)

## [Randomization.Windows](../../LevyIntegration/Randomization/Windows.lean)

Deterministic finite-dimensional laws and finite-control windows.

- **Results** · [`LocalTriplet.integrated_charFun_pi`](../../LevyIntegration/Randomization/Windows.lean#L25) · [`LocalTriplet.independently_scattered`](../../LevyIntegration/Randomization/Windows.lean#L33) · [`LocalTriplet.control_eq`](../../LevyIntegration/Randomization/Windows.lean#L42) · [`LocalTriplet.integral`](../../LevyIntegration/Randomization/Windows.lean#L49) · [`LocalTriplet.levy_khintchine`](../../LevyIntegration/Randomization/Windows.lean#L53) · [`LocalTriplet.value_independent`](../../LevyIntegration/Randomization/Windows.lean#L59) · [`LocalTriplet.countably_additive_ae`](../../LevyIntegration/Randomization/Windows.lean#L64)
- **Definitions and types** · [`LocalTriplet.control`](../../LevyIntegration/Randomization/Windows.lean#L39) · [`LocalTriplet.Window`](../../LevyIntegration/Randomization/Windows.lean#L40) · [`LocalTriplet.value`](../../LevyIntegration/Randomization/Windows.lean#L47)

## [Randomization](../../LevyIntegration/Randomization.lean)

Space–time integration directly from measurable families of Lévy triplets.
