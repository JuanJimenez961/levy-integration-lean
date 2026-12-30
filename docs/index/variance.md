# Finite-variance white and colored jump noise

[All topics](../../README.md#complete-declaration-index)

Names omit the leading `LevyIntegration.` namespace. Links open the declaration in its source file.

## [Variance.Bracket](../../LevyIntegration/Variance/Bracket.lean)

Predictability of the integrated variance and almost sure continuity and monotonicity of its paths.

- **Results** · [`Noise.varianceProcess_paths`](../../LevyIntegration/Variance/Bracket.lean#L56) · [`Noise.Predictable.varianceProcess_predictable`](../../LevyIntegration/Variance/Bracket.lean#L146)
- **Private proofs** · [`Noise.square_mono`](../../LevyIntegration/Variance/Bracket.lean#L27) · [`Noise.square_limit`](../../LevyIntegration/Variance/Bracket.lean#L37) · [`Noise.squareWeight_past`](../../LevyIntegration/Variance/Bracket.lean#L92) · [`Noise.squareWeight_meas`](../../LevyIntegration/Variance/Bracket.lean#L109) · [`Noise.squareWeight_predictable`](../../LevyIntegration/Variance/Bracket.lean#L116)
- **Private definitions** · [`Noise.squareWeight`](../../LevyIntegration/Variance/Bracket.lean#L89)

## [Variance.Centering](../../LevyIntegration/Variance/Centering.lean)

Large-jump centering, drift identities, admissibility and cancellation of the local drift at p = 2 for the full jump product.

- **Results** · [`Noise.White.tail_integrable`](../../LevyIntegration/Variance/Centering.lean#L27) · [`Noise.White.drift_base`](../../LevyIntegration/Variance/Centering.lean#L37) · [`Noise.White.drift_eq`](../../LevyIntegration/Variance/Centering.lean#L50) · [`Noise.White.characteristic_le`](../../LevyIntegration/Variance/Centering.lean#L63) · [`Noise.White.admissible_of_path`](../../LevyIntegration/Variance/Centering.lean#L80) · [`Noise.White.admissible`](../../LevyIntegration/Variance/Centering.lean#L90) · [`Noise.White.localDrift_zero`](../../LevyIntegration/Variance/Centering.lean#L95)

## [Variance.Colored.Basic](../../LevyIntegration/Variance/Colored/Basic.lean)

Physical domain, compensated and Daniell equivalences, uniqueness, covariance and the difference isometry. [BJ](../../README.md#ref-bj)

- **Results** · [`Noise.ColorDomain.transformed`](../../LevyIntegration/Variance/Colored/Basic.lean#L34) · [`Noise.White.exists_colored`](../../LevyIntegration/Variance/Colored/Basic.lean#L44) · [`Noise.White.colored_iff_compensated`](../../LevyIntegration/Variance/Colored/Basic.lean#L49) · [`Noise.White.colored_iff_daniell`](../../LevyIntegration/Variance/Colored/Basic.lean#L54) · [`Noise.ColoredIntegral.unique`](../../LevyIntegration/Variance/Colored/Basic.lean#L59) · [`Noise.ColoredIntegral.mean_zero`](../../LevyIntegration/Variance/Colored/Basic.lean#L63) · [`Noise.ColoredIntegral.memLp`](../../LevyIntegration/Variance/Colored/Basic.lean#L67) · [`Noise.ColoredIntegral.isometry`](../../LevyIntegration/Variance/Colored/Basic.lean#L70) · [`Noise.ColoredIntegral.covariance`](../../LevyIntegration/Variance/Colored/Basic.lean#L75) · [`Noise.ColorDomain.sub`](../../LevyIntegration/Variance/Colored/Basic.lean#L81) · [`Noise.ColoredIntegral.sub`](../../LevyIntegration/Variance/Colored/Basic.lean#L90) · [`Noise.ColoredIntegral.difference_isometry`](../../LevyIntegration/Variance/Colored/Basic.lean#L100)
- **Definitions and types** · [`Noise.ColorDomain`](../../LevyIntegration/Variance/Colored/Basic.lean#L28) · [`Noise.ColoredIntegral`](../../LevyIntegration/Variance/Colored/Basic.lean#L38)

## [Variance.Colored.Completion](../../LevyIntegration/Variance/Colored/Completion.lean)

The transformed span and its closure, norm scaling and independence of the approximating sequence.

- **Results** · [`Noise.ColorDomain.smul`](../../LevyIntegration/Variance/Colored/Completion.lean#L26) · [`Noise.ColoredIntegral.smul`](../../LevyIntegration/Variance/Colored/Completion.lean#L36) · [`Noise.ColoredIntegral.add`](../../LevyIntegration/Variance/Colored/Completion.lean#L42) · [`Noise.ColorDomain.coe_transformL2`](../../LevyIntegration/Variance/Colored/Completion.lean#L51) · [`Noise.ColorDomain.mem_colorSpan`](../../LevyIntegration/Variance/Colored/Completion.lean#L60) · [`Noise.colorSpan_le`](../../LevyIntegration/Variance/Colored/Completion.lean#L64) · [`Noise.White.norm_coloredL2`](../../LevyIntegration/Variance/Colored/Completion.lean#L87) · [`Noise.White.coloredL2_eq`](../../LevyIntegration/Variance/Colored/Completion.lean#L94) · [`Noise.White.coloredL2_limit`](../../LevyIntegration/Variance/Colored/Completion.lean#L104)
- **Definitions and types** · [`Noise.ColorDomain.transformL2`](../../LevyIntegration/Variance/Colored/Completion.lean#L47) · [`Noise.colorSpan`](../../LevyIntegration/Variance/Colored/Completion.lean#L57) · [`Noise.colorSpace`](../../LevyIntegration/Variance/Colored/Completion.lean#L71) · [`Noise.ColorDomain.toColorSpace`](../../LevyIntegration/Variance/Colored/Completion.lean#L74) · [`Noise.White.onColorSpan`](../../LevyIntegration/Variance/Colored/Completion.lean#L77) · [`Noise.White.coloredL2`](../../LevyIntegration/Variance/Colored/Completion.lean#L83)

## [Variance.Colored.Convolution](../../LevyIntegration/Variance/Colored/Convolution.lean)

Spatial convolution, measurability, predictability and algebra under the convolution hypotheses. [B](../../README.md#ref-b) [BJ](../../README.md#ref-bj)

- **Results** · [`spatial_measurable`](../../LevyIntegration/Variance/Colored/Convolution.lean#L37) · [`Noise.Predictable.color`](../../LevyIntegration/Variance/Colored/Convolution.lean#L46) · [`color_indicator`](../../LevyIntegration/Variance/Colored/Convolution.lean#L64) · [`color_smul`](../../LevyIntegration/Variance/Colored/Convolution.lean#L71) · [`Convolvable.sub`](../../LevyIntegration/Variance/Colored/Convolution.lean#L76) · [`Convolvable.color_sub`](../../LevyIntegration/Variance/Colored/Convolution.lean#L82)
- **Definitions and types** · [`spatial`](../../LevyIntegration/Variance/Colored/Convolution.lean#L25) · [`color`](../../LevyIntegration/Variance/Colored/Convolution.lean#L29) · [`Convolvable`](../../LevyIntegration/Variance/Colored/Convolution.lean#L33)

## [Variance.Colored.Examples](../../LevyIntegration/Variance/Colored/Examples.lean)

Both endpoint Young bounds and the resulting test and indicator classes. [G](../../README.md#ref-g)

- **Results** · [`spatial_young`](../../LevyIntegration/Variance/Colored/Examples.lean#L82) · [`spatial_comm`](../../LevyIntegration/Variance/Colored/Examples.lean#L111) · [`spatial_young_left`](../../LevyIntegration/Variance/Colored/Examples.lean#L118) · [`Noise.ColorTest.of_integrable`](../../LevyIntegration/Variance/Colored/Examples.lean#L132) · [`Noise.ColorTest.indicator`](../../LevyIntegration/Variance/Colored/Examples.lean#L138) · [`Noise.ColorTest.of_integrable_kernel`](../../LevyIntegration/Variance/Colored/Examples.lean#L145) · [`Noise.ColorTest.indicator_of_integrable_kernel`](../../LevyIntegration/Variance/Colored/Examples.lean#L151)
- **Private proofs** · [`weighted_square_integrable`](../../LevyIntegration/Variance/Colored/Examples.lean#L24) · [`weighted_cauchy`](../../LevyIntegration/Variance/Colored/Examples.lean#L39)

## [Variance.Colored.Kernel](../../LevyIntegration/Variance/Colored/Kernel.lean)

Kernel symmetry, sufficient Fubini conditions and the double-integral covariance formula. [BJ](../../README.md#ref-bj)

- **Results** · [`covarianceKernel_measurable`](../../LevyIntegration/Variance/Colored/Kernel.lean#L28) · [`covarianceKernel_integrable`](../../LevyIntegration/Variance/Colored/Kernel.lean#L35) · [`covarianceKernel_sub`](../../LevyIntegration/Variance/Colored/Kernel.lean#L40) · [`covarianceKernel_neg`](../../LevyIntegration/Variance/Colored/Kernel.lean#L46) · [`ColorFubini.of_abs_square`](../../LevyIntegration/Variance/Colored/Kernel.lean#L60) · [`ColorFubini.of_nonneg`](../../LevyIntegration/Variance/Colored/Kernel.lean#L83) · [`ColorFubini.integrable`](../../LevyIntegration/Variance/Colored/Kernel.lean#L96) · [`ColorFubini.inner`](../../LevyIntegration/Variance/Colored/Kernel.lean#L102) · [`Noise.ColorValue.kernel_covariance`](../../LevyIntegration/Variance/Colored/Kernel.lean#L120)
- **Definitions and types** · [`covarianceKernel`](../../LevyIntegration/Variance/Colored/Kernel.lean#L25) · [`ColorFubini`](../../LevyIntegration/Variance/Colored/Kernel.lean#L55)
- **Private proofs** · [`shift_product`](../../LevyIntegration/Variance/Colored/Kernel.lean#L90)

## [Variance.Colored.Process](../../LevyIntegration/Variance/Colored/Process.lean)

Local domains, càdlàg martingales, compensated squares, stopping and terminal values.

- **Results** · [`Noise.LocalColorDomain.transformed`](../../LevyIntegration/Variance/Colored/Process.lean#L31) · [`Noise.LocalColorDomain.restrict`](../../LevyIntegration/Variance/Colored/Process.lean#L34) · [`Noise.LocalColorDomain.stopped`](../../LevyIntegration/Variance/Colored/Process.lean#L44) · [`Noise.ColoredProcess.at_time`](../../LevyIntegration/Variance/Colored/Process.lean#L69) · [`Noise.ColoredProcess.martingale`](../../LevyIntegration/Variance/Colored/Process.lean#L75) · [`Noise.ColoredProcess.square_martingale`](../../LevyIntegration/Variance/Colored/Process.lean#L79) · [`Noise.ColoredProcess.stopped`](../../LevyIntegration/Variance/Colored/Process.lean#L83) · [`Noise.White.colored_process_exists`](../../LevyIntegration/Variance/Colored/Process.lean#L90) · [`Noise.White.colored_cadlag`](../../LevyIntegration/Variance/Colored/Process.lean#L97) · [`Noise.ColoredProcess.stopped_indistinguishable`](../../LevyIntegration/Variance/Colored/Process.lean#L108) · [`Noise.White.colorTest_cadlag`](../../LevyIntegration/Variance/Colored/Process.lean#L118) · [`Noise.ColoredProcess.stoppedValue`](../../LevyIntegration/Variance/Colored/Process.lean#L126)
- **Definitions and types** · [`Noise.LocalColorDomain`](../../LevyIntegration/Variance/Colored/Process.lean#L25) · [`Noise.ColoredProcess`](../../LevyIntegration/Variance/Colored/Process.lean#L63)

## [Variance.Colored.Test](../../LevyIntegration/Variance/Colored/Test.lean)

Spatial tests, commutation with time restrictions and stopping, and mixed covariance. [BJ](../../README.md#ref-bj)

- **Results** · [`Noise.ColorTest.transformed`](../../LevyIntegration/Variance/Colored/Test.lean#L32) · [`Noise.color_upTo`](../../LevyIntegration/Variance/Colored/Test.lean#L36) · [`Noise.color_stopAt`](../../LevyIntegration/Variance/Colored/Test.lean#L41) · [`Noise.color_testField`](../../LevyIntegration/Variance/Colored/Test.lean#L46) · [`Noise.ColorTest.domain`](../../LevyIntegration/Variance/Colored/Test.lean#L49) · [`Noise.White.colorValue_exists`](../../LevyIntegration/Variance/Colored/Test.lean#L66) · [`Noise.ColorValue.integral`](../../LevyIntegration/Variance/Colored/Test.lean#L71) · [`Noise.ColorValue.covariance`](../../LevyIntegration/Variance/Colored/Test.lean#L77)
- **Definitions and types** · [`Noise.ColorTest`](../../LevyIntegration/Variance/Colored/Test.lean#L26) · [`Noise.ColorValue`](../../LevyIntegration/Variance/Colored/Test.lean#L63)

## [Variance.Colored](../../LevyIntegration/Variance/Colored.lean)

Spatially colored noise, integration, covariance and stopping.


## [Variance.Covariance](../../LevyIntegration/Variance/Covariance.lean)

Finite-energy criteria, the exact second moment and mixed covariance for predictable integrands. [BJ](../../README.md#ref-bj)

- **Results** · [`Noise.fieldEnergy_prod`](../../LevyIntegration/Variance/Covariance.lean#L28) · [`Noise.fieldEnergy_ne_top_iff`](../../LevyIntegration/Variance/Covariance.lean#L32) · [`Noise.White.energy_eq`](../../LevyIntegration/Variance/Covariance.lean#L64) · [`Noise.White.memLp`](../../LevyIntegration/Variance/Covariance.lean#L70) · [`Noise.White.second_moment`](../../LevyIntegration/Variance/Covariance.lean#L75) · [`Noise.White.covariance`](../../LevyIntegration/Variance/Covariance.lean#L84)
- **Private proofs** · [`Noise.integral_square`](../../LevyIntegration/Variance/Covariance.lean#L39) · [`Noise.polarize`](../../LevyIntegration/Variance/Covariance.lean#L49)

## [Variance.Energy](../../LevyIntegration/Variance/Energy.lean)

The centered finite-variance hypothesis and factorization of the marked energy. [BJ](../../README.md#ref-bj)

- **Results** · [`Noise.mark_energy`](../../LevyIntegration/Variance/Energy.lean#L37) · [`Noise.jump_energy_path`](../../LevyIntegration/Variance/Energy.lean#L44) · [`Noise.jump_energy`](../../LevyIntegration/Variance/Energy.lean#L54) · [`Noise.White.finite_energy`](../../LevyIntegration/Variance/Energy.lean#L61)
- **Definitions and types** · [`Noise.variance`](../../LevyIntegration/Variance/Energy.lean#L25) · [`Noise.White`](../../LevyIntegration/Variance/Energy.lean#L29) · [`Noise.fieldEnergy`](../../LevyIntegration/Variance/Energy.lean#L34)

## [Variance.Exact](../../LevyIntegration/Variance/Exact.lean)

Exact compensated Poisson isometry for square-integrable predictable marked inputs. [E](../../README.md#ref-e)

- **Results** · [`Noise.CompensatedL2.energy_eq`](../../LevyIntegration/Variance/Exact.lean#L180)
- **Private proofs** · [`Noise.slice_predictable`](../../LevyIntegration/Variance/Exact.lean#L31) · [`Noise.slice_first`](../../LevyIntegration/Variance/Exact.lean#L45) · [`Noise.slice_isometry`](../../LevyIntegration/Variance/Exact.lean#L64) · [`Noise.approx_marks`](../../LevyIntegration/Variance/Exact.lean#L91) · [`Noise.root_two`](../../LevyIntegration/Variance/Exact.lean#L145) · [`Noise.norm_triang`](../../LevyIntegration/Variance/Exact.lean#L151) · [`Noise.norm_limit_le`](../../LevyIntegration/Variance/Exact.lean#L156) · [`Noise.sq_limit_norm`](../../LevyIntegration/Variance/Exact.lean#L170)
- **Private definitions** · [`Noise.slice`](../../LevyIntegration/Variance/Exact.lean#L28)

## [Variance.Extension](../../LevyIntegration/Variance/Extension.lean)

Extension of a continuous linear map with a fixed norm scaling to the closure of a subspace.

- **Results** · [`extendIntegral_apply`](../../LevyIntegration/Variance/Extension.lean#L28) · [`norm_extendIntegral`](../../LevyIntegration/Variance/Extension.lean#L36)
- **Definitions and types** · [`extendIntegral`](../../LevyIntegration/Variance/Extension.lean#L24)

## [Variance.Martingale](../../LevyIntegration/Variance/Martingale.lean)

Increment identities, the martingale property, integrated variance and the compensated square. [W](../../README.md#ref-w)

- **Results** · [`Noise.White.mean_zero`](../../LevyIntegration/Variance/Martingale.lean#L31) · [`Noise.White.locally_admissible`](../../LevyIntegration/Variance/Martingale.lean#L35) · [`Noise.White.memLp_process`](../../LevyIntegration/Variance/Martingale.lean#L39) · [`Noise.White.setIntegral_increment`](../../LevyIntegration/Variance/Martingale.lean#L95) · [`Noise.White.increment_isometry`](../../LevyIntegration/Variance/Martingale.lean#L106) · [`Noise.White.martingale`](../../LevyIntegration/Variance/Martingale.lean#L138) · [`Noise.White.exists_martingale`](../../LevyIntegration/Variance/Martingale.lean#L154) · [`Noise.Predictable.varianceProcess_adapted`](../../LevyIntegration/Variance/Martingale.lean#L163) · [`Noise.LocallySquareIntegrable.memLp_two`](../../LevyIntegration/Variance/Martingale.lean#L170) · [`Noise.varianceProcess_integrable`](../../LevyIntegration/Variance/Martingale.lean#L175) · [`Noise.White.setIntegral_square`](../../LevyIntegration/Variance/Martingale.lean#L202) · [`Noise.White.square_martingale`](../../LevyIntegration/Variance/Martingale.lean#L237)
- **Definitions and types** · [`Noise.LocallySquareIntegrable`](../../LevyIntegration/Variance/Martingale.lean#L28) · [`Noise.varianceProcess`](../../LevyIntegration/Variance/Martingale.lean#L160)
- **Private proofs** · [`Noise.predictable_test`](../../LevyIntegration/Variance/Martingale.lean#L47) · [`Noise.test_energy`](../../LevyIntegration/Variance/Martingale.lean#L57) · [`Noise.masked_increment`](../../LevyIntegration/Variance/Martingale.lean#L65) · [`Noise.indicatorSq_integrable`](../../LevyIntegration/Variance/Martingale.lean#L184) · [`Noise.integral_varianceProcess`](../../LevyIntegration/Variance/Martingale.lean#L189)
- **Private definitions** · [`Noise.testField`](../../LevyIntegration/Variance/Martingale.lean#L44) · [`Noise.indicatorSq`](../../LevyIntegration/Variance/Martingale.lean#L181)

## [Variance.Mean](../../LevyIntegration/Variance/Mean.lean)

Square integrability and mean zero of the compensated limit. [E](../../README.md#ref-e)

- **Results** · [`Noise.centered_mean`](../../LevyIntegration/Variance/Mean.lean#L52) · [`Noise.CompensatedL2.memLp_two`](../../LevyIntegration/Variance/Mean.lean#L66) · [`Noise.CompensatedL2.integrable`](../../LevyIntegration/Variance/Mean.lean#L72) · [`Noise.CompensatedL2.mean_zero`](../../LevyIntegration/Variance/Mean.lean#L77)
- **Private proofs** · [`Noise.expected_mark_integral`](../../LevyIntegration/Variance/Mean.lean#L24)

## [Variance.Operator](../../LevyIntegration/Variance/Operator.lean)

Continuous linear integration on predictable square-integrable classes and its exact norm scaling.

- **Results** · [`Noise.White.l2_exists`](../../LevyIntegration/Variance/Operator.lean#L40) · [`Noise.White.l2_norm`](../../LevyIntegration/Variance/Operator.lean#L76) · [`Noise.White.integralL2_eq`](../../LevyIntegration/Variance/Operator.lean#L93) · [`Noise.White.norm_integralL2`](../../LevyIntegration/Variance/Operator.lean#L98)
- **Definitions and types** · [`Noise.predictableL2`](../../LevyIntegration/Variance/Operator.lean#L25) · [`Noise.White.l2Map`](../../LevyIntegration/Variance/Operator.lean#L52) · [`Noise.White.integralL2`](../../LevyIntegration/Variance/Operator.lean#L90)
- **Private proofs** · [`Noise.l2_energy`](../../LevyIntegration/Variance/Operator.lean#L35) · [`Noise.norm_sq_real`](../../LevyIntegration/Variance/Operator.lean#L71)

## [Variance.Process](../../LevyIntegration/Variance/Process.lean)

Càdlàg square-integrable martingale versions for local fields and tests. [B](../../README.md#ref-b)

- **Results** · [`Noise.White.cadlag_martingale`](../../LevyIntegration/Variance/Process.lean#L24) · [`Noise.White.test_cadlag`](../../LevyIntegration/Variance/Process.lean#L35)

## [Variance.Test](../../LevyIntegration/Variance/Test.lean)

Deterministic space-time functions, spatial tests and indicator covariances. [B](../../README.md#ref-b) [BJ](../../README.md#ref-bj)

- **Results** · [`Noise.deterministic_energy_eq`](../../LevyIntegration/Variance/Test.lean#L26) · [`Noise.deterministic_energy`](../../LevyIntegration/Variance/Test.lean#L30) · [`Noise.White.deterministic_covariance`](../../LevyIntegration/Variance/Test.lean#L39) · [`Noise.testField_predictable`](../../LevyIntegration/Variance/Test.lean#L52) · [`Noise.testField_energy`](../../LevyIntegration/Variance/Test.lean#L95) · [`Noise.White.test_process_exists`](../../LevyIntegration/Variance/Test.lean#L100) · [`Noise.White.test_covariance`](../../LevyIntegration/Variance/Test.lean#L126) · [`Noise.White.test_variance`](../../LevyIntegration/Variance/Test.lean#L137) · [`Noise.White.indicator_covariance`](../../LevyIntegration/Variance/Test.lean#L143) · [`Noise.White.basis_covariance`](../../LevyIntegration/Variance/Test.lean#L164)
- **Definitions and types** · [`Noise.testField`](../../LevyIntegration/Variance/Test.lean#L50)
- **Private proofs** · [`Noise.timed_meas`](../../LevyIntegration/Variance/Test.lean#L59) · [`Noise.timed_test`](../../LevyIntegration/Variance/Test.lean#L64) · [`Noise.timed_energy`](../../LevyIntegration/Variance/Test.lean#L70) · [`Noise.timed_mem`](../../LevyIntegration/Variance/Test.lean#L85) · [`Noise.timed_product`](../../LevyIntegration/Variance/Test.lean#L105)
- **Private definitions** · [`Noise.timed`](../../LevyIntegration/Variance/Test.lean#L56)

## [Variance.White](../../LevyIntegration/Variance/White.lean)

Equivalence of the general, Daniell and compensated white integrals. [B](../../README.md#ref-b) [BJ](../../README.md#ref-bj)

- **Results** · [`Noise.White.approx_eq`](../../LevyIntegration/Variance/White.lean#L37) · [`Noise.CompensatedL2.congr_right`](../../LevyIntegration/Variance/White.lean#L54) · [`Noise.White.integral_iff`](../../LevyIntegration/Variance/White.lean#L65) · [`Noise.White.extension_iff`](../../LevyIntegration/Variance/White.lean#L80) · [`Noise.White.exists_integral`](../../LevyIntegration/Variance/White.lean#L86)
- **Private proofs** · [`Noise.retained_adjust`](../../LevyIntegration/Variance/White.lean#L26)

## [Variance](../../LevyIntegration/Variance.lean)

Finite-variance white and spatially colored Lévy noise.
