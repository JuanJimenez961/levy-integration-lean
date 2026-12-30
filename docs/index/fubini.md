# Stochastic Fubini and parameterized integrals

[All topics](../../README.md#complete-declaration-index)

Names omit the leading `LevyIntegration.` namespace. Links open the declaration in its source file.

## [Fubini.Bounds](../../LevyIntegration/Fubini/Bounds.lean)

Changing the split between compensated and uncompensated jumps.

- **Results** · [`Noise.truncation_split_bound`](../../LevyIntegration/Fubini/Bounds.lean#L22) · [`Noise.jump_split`](../../LevyIntegration/Fubini/Bounds.lean#L36) · [`Noise.split_bounds`](../../LevyIntegration/Fubini/Bounds.lean#L46) · [`Noise.split_moment`](../../LevyIntegration/Fubini/Bounds.lean#L77) · [`Noise.AdjustedDrift.identity`](../../LevyIntegration/Fubini/Bounds.lean#L107)
- **Definitions and types** · [`Noise.AdjustedDrift`](../../LevyIntegration/Fubini/Bounds.lean#L102)

## [Fubini.Budget](../../LevyIntegration/Fubini/Budget.lean)

A common stopping clock for parameterized integrals.

- **Results** · [`Noise.measurable_fubiniDensity`](../../LevyIntegration/Fubini/Budget.lean#L29) · [`Noise.fubiniDensity_zero`](../../LevyIntegration/Fubini/Budget.lean#L36) · [`Noise.fubiniDensity_moments`](../../LevyIntegration/Fubini/Budget.lean#L39) · [`Noise.density_localization`](../../LevyIntegration/Fubini/Budget.lean#L66)
- **Definitions and types** · [`Noise.fubiniDensity`](../../LevyIntegration/Fubini/Budget.lean#L25)

## [Fubini.Colored](../../LevyIntegration/Fubini/Colored.lean)

Parameter integration before or after spatial coloring.

- **Results** · [`Noise.JointPredictable.color`](../../LevyIntegration/Fubini/Colored.lean#L21) · [`Noise.ColorExchange.swap`](../../LevyIntegration/Fubini/Colored.lean#L50) · [`Noise.GaussianWhite.colored_fubini`](../../LevyIntegration/Fubini/Colored.lean#L64)
- **Definitions and types** · [`Noise.ColorExchange`](../../LevyIntegration/Fubini/Colored.lean#L45)

## [Fubini.Comparison](../../LevyIntegration/Fubini/Comparison.lean)

Verifying the stochastic Fubini conditions by predictable domination.

- **Results** · [`Noise.JumpFubini.of_envelope`](../../LevyIntegration/Fubini/Comparison.lean#L34) · [`Noise.MixedBasis.FubiniConditions.of_envelope`](../../LevyIntegration/Fubini/Comparison.lean#L53) · [`Noise.jump_fubini_of_envelope`](../../LevyIntegration/Fubini/Comparison.lean#L101) · [`Noise.MixedBasis.fubini_of_envelope`](../../LevyIntegration/Fubini/Comparison.lean#L112)
- **Private proofs** · [`Noise.mark_bound`](../../LevyIntegration/Fubini/Comparison.lean#L22) · [`Noise.real_bound`](../../LevyIntegration/Fubini/Comparison.lean#L29) · [`Noise.envelopes`](../../LevyIntegration/Fubini/Comparison.lean#L65)

## [Fubini.Difference](../../LevyIntegration/Fubini/Difference.lean)

Linearity for compensated predictable mark fields in L².

- **Results** · [`Noise.RealPredictable.square_finite`](../../LevyIntegration/Fubini/Difference.lean#L22) · [`Noise.RealPredictable.first_iff`](../../LevyIntegration/Fubini/Difference.lean#L31) · [`Noise.RealPredictable.centered_sub`](../../LevyIntegration/Fubini/Difference.lean#L38) · [`Noise.CompensatedL2.sub`](../../LevyIntegration/Fubini/Difference.lean#L58)
- **Private proofs** · [`Noise.bound`](../../LevyIntegration/Fubini/Difference.lean#L49)

## [Fubini.Envelope](../../LevyIntegration/Fubini/Envelope.lean)

Integrable parameter envelopes and almost surely finite Gaussian energy.

- **Results** · [`Fubini.l1_envelope`](../../LevyIntegration/Fubini/Envelope.lean#L19) · [`Fubini.l2_envelope`](../../LevyIntegration/Fubini/Envelope.lean#L27) · [`Noise.energy_cover`](../../LevyIntegration/Fubini/Envelope.lean#L58) · [`Noise.GaussianWhite.fubini_of_envelope`](../../LevyIntegration/Fubini/Envelope.lean#L64)

## [Fubini.Gaussian](../../LevyIntegration/Fubini/Gaussian.lean)

Stochastic Fubini for Gaussian white noise.

- **Results** · [`Noise.GaussianWhite.fubini`](../../LevyIntegration/Fubini/Gaussian.lean#L37)
- **Private proofs** · [`Noise.GaussianWhite.realization`](../../LevyIntegration/Fubini/Gaussian.lean#L24)

## [Fubini.Integral](../../LevyIntegration/Fubini/Integral.lean)

Evaluating a Bochner integral of L² classes.

- **Results** · [`Fubini.norm_section_le`](../../LevyIntegration/Fubini/Integral.lean#L27) · [`Fubini.integrable_prod_restrict`](../../LevyIntegration/Fubini/Integral.lean#L42) · [`Fubini.integral_ae`](../../LevyIntegration/Fubini/Integral.lean#L57) · [`Fubini.memLp_integral`](../../LevyIntegration/Fubini/Integral.lean#L73)
- **Private proofs** · [`Fubini.finite`](../../LevyIntegration/Fubini/Integral.lean#L22)

## [Fubini.Jump](../../LevyIntegration/Fubini/Jump.lean)

Stochastic Fubini for the Lévy integral with drift and jumps.

- **Results** · [`Noise.drift_fubini`](../../LevyIntegration/Fubini/Jump.lean#L40) · [`Noise.jump_fubini`](../../LevyIntegration/Fubini/Jump.lean#L56)
- **Definitions and types** · [`Noise.JumpFubini`](../../LevyIntegration/Fubini/Jump.lean#L24)

## [Fubini.Large](../../LevyIntegration/Fubini/Large.lean)

Fubini for integrable, uncompensated jumps.

- **Results** · [`Noise.JointMarked.integrable_sample`](../../LevyIntegration/Fubini/Large.lean#L23) · [`Noise.sample_fubini`](../../LevyIntegration/Fubini/Large.lean#L52)

## [Fubini.LocalColor](../../LevyIntegration/Fubini/LocalColor.lean)

Local stochastic Fubini for spatially colored Gaussian noise.

- **Results** · [`Noise.GaussianWhite.LocalIntegral.replace`](../../LevyIntegration/Fubini/LocalColor.lean#L24) · [`Noise.GaussianWhite.colored_fubini_of_envelope`](../../LevyIntegration/Fubini/LocalColor.lean#L42)

## [Fubini.Localization](../../LevyIntegration/Fubini/Localization.lean)

Localization of stochastic Fubini.

- **Results** · [`Noise.IntegralLaws.local_fubini_field`](../../LevyIntegration/Fubini/Localization.lean#L55) · [`Noise.IntegralLaws.local_fubini`](../../LevyIntegration/Fubini/Localization.lean#L91) · [`Noise.GaussianWhite.local_fubini`](../../LevyIntegration/Fubini/Localization.lean#L104) · [`Noise.local_jump_fubini`](../../LevyIntegration/Fubini/Localization.lean#L117) · [`Noise.MixedBasis.local_fubini`](../../LevyIntegration/Fubini/Localization.lean#L131) · [`Noise.JointPredictable.restrict`](../../LevyIntegration/Fubini/Localization.lean#L141)
- **Definitions and types** · [`Noise.HasFubini`](../../LevyIntegration/Fubini/Localization.lean#L29)
- **Private proofs** · [`Noise.recover`](../../LevyIntegration/Fubini/Localization.lean#L35)

## [Fubini.Mixed](../../LevyIntegration/Fubini/Mixed.lean)

Stochastic Fubini for the mixed Daniell integral.

- **Results** · [`Noise.MixedBasis.fubiniConditions_of_zero`](../../LevyIntegration/Fubini/Mixed.lean#L33) · [`Noise.MixedBasis.fubini`](../../LevyIntegration/Fubini/Mixed.lean#L39)
- **Definitions and types** · [`Noise.MixedBasis.FubiniConditions`](../../LevyIntegration/Fubini/Mixed.lean#L27)

## [Fubini.Operator](../../LevyIntegration/Fubini/Operator.lean)

Interchanging parameter integration with a Hilbert space operator.

- **Results** · [`Fubini.operator`](../../LevyIntegration/Fubini/Operator.lean#L23) · [`Fubini.exchange`](../../LevyIntegration/Fubini/Operator.lean#L43)

## [Fubini.Poisson](../../LevyIntegration/Fubini/Poisson.lean)

Stochastic Fubini for general compensated Poisson integrands.

- **Results** · [`Noise.compensated_operator`](../../LevyIntegration/Fubini/Poisson.lean#L54) · [`Noise.compensated_fubini`](../../LevyIntegration/Fubini/Poisson.lean#L69)
- **Private proofs** · [`Noise.norm_eq`](../../LevyIntegration/Fubini/Poisson.lean#L27) · [`Noise.gram`](../../LevyIntegration/Fubini/Poisson.lean#L39)
- **Private definitions** · [`Noise.pairs`](../../LevyIntegration/Fubini/Poisson.lean#L22)

## [Fubini.Predictable](../../LevyIntegration/Fubini/Predictable.lean)

Parameterized predictable fields and their integrals.

- **Results** · [`Noise.JointPredictable.section_predictable`](../../LevyIntegration/Fubini/Predictable.lean#L34) · [`Noise.JointMarked.section_predictable`](../../LevyIntegration/Fubini/Predictable.lean#L38) · [`Noise.JointPredictable.smul`](../../LevyIntegration/Fubini/Predictable.lean#L42) · [`Noise.JointPredictable.jump`](../../LevyIntegration/Fubini/Predictable.lean#L46) · [`Noise.JointMarked.test`](../../LevyIntegration/Fubini/Predictable.lean#L61) · [`Noise.JointPredictable.integral`](../../LevyIntegration/Fubini/Predictable.lean#L67) · [`Noise.JointMarked.integral`](../../LevyIntegration/Fubini/Predictable.lean#L75)
- **Definitions and types** · [`Noise.JointPredictable`](../../LevyIntegration/Fubini/Predictable.lean#L22) · [`Noise.JointMarked`](../../LevyIntegration/Fubini/Predictable.lean#L28)

## [Fubini.Representative](../../LevyIntegration/Fubini/Representative.lean)

Joint representatives of parameterized L² classes.

- **Results** · [`Fubini.joint`](../../LevyIntegration/Fubini/Representative.lean#L59) · [`Fubini.joint_ae`](../../LevyIntegration/Fubini/Representative.lean#L74)
- **Private proofs** · [`Fubini.simple_joint`](../../LevyIntegration/Fubini/Representative.lean#L24) · [`Fubini.approx`](../../LevyIntegration/Fubini/Representative.lean#L44)

## [Fubini.Sample](../../LevyIntegration/Fubini/Sample.lean)

Joint representatives for uncompensated Poisson sums.

- **Results** · [`Noise.joint_sample_nonneg`](../../LevyIntegration/Fubini/Sample.lean#L48) · [`Noise.JointMarked.sample`](../../LevyIntegration/Fubini/Sample.lean#L74)
- **Private proofs** · [`Noise.clipped_eq`](../../LevyIntegration/Fubini/Sample.lean#L35)
- **Private definitions** · [`Noise.clipped`](../../LevyIntegration/Fubini/Sample.lean#L28)
- **Private instances** · [`Noise.instIsFiniteKernelProdMarkClipped`](../../LevyIntegration/Fubini/Sample.lean#L41)

## [Fubini.Sections](../../LevyIntegration/Fubini/Sections.lean)

Strong measurability of L² sections without separability assumptions.

- **Results** · [`Fubini.norm_sq`](../../LevyIntegration/Fubini/Sections.lean#L48) · [`Fubini.sections`](../../LevyIntegration/Fubini/Sections.lean#L168) · [`Fubini.integrable_sections`](../../LevyIntegration/Fubini/Sections.lean#L190)
- **Private proofs** · [`Fubini.Sections.const`](../../LevyIntegration/Fubini/Sections.lean#L23) · [`Fubini.Sections.indicator`](../../LevyIntegration/Fubini/Sections.lean#L27) · [`Fubini.Sections.add`](../../LevyIntegration/Fubini/Sections.lean#L36) · [`Fubini.Sections.sub`](../../LevyIntegration/Fubini/Sections.lean#L42) · [`Fubini.Sections.limit`](../../LevyIntegration/Fubini/Sections.lean#L53) · [`Fubini.mask_union`](../../LevyIntegration/Fubini/Sections.lean#L88) · [`Fubini.mask_sections`](../../LevyIntegration/Fubini/Sections.lean#L97) · [`Fubini.cut_simple`](../../LevyIntegration/Fubini/Sections.lean#L150)
- **Private definitions** · [`Fubini.Sections`](../../LevyIntegration/Fubini/Sections.lean#L20) · [`Fubini.mask`](../../LevyIntegration/Fubini/Sections.lean#L85)

## [Fubini.Split](../../LevyIntegration/Fubini/Split.lean)

An L² compensated term plus an L¹ Poisson sum.

- **Results** · [`Noise.integral_of_small`](../../LevyIntegration/Fubini/Split.lean#L22) · [`Noise.integral_of_split`](../../LevyIntegration/Fubini/Split.lean#L44)

## [Fubini.Truncation](../../LevyIntegration/Fubini/Truncation.lean)

A fixed mark truncation for parameter integrals.

- **Results** · [`Noise.changedDrift_cutoff`](../../LevyIntegration/Fubini/Truncation.lean#L31) · [`Noise.JointPredictable.markWith`](../../LevyIntegration/Fubini/Truncation.lean#L34) · [`Noise.Predictable.markWith`](../../LevyIntegration/Fubini/Truncation.lean#L48) · [`Noise.changedDrift_eq`](../../LevyIntegration/Fubini/Truncation.lean#L54) · [`Noise.integral_of_truncation`](../../LevyIntegration/Fubini/Truncation.lean#L66) · [`Noise.markWith_integral`](../../LevyIntegration/Fubini/Truncation.lean#L82)
- **Definitions and types** · [`Noise.markWith`](../../LevyIntegration/Fubini/Truncation.lean#L24) · [`Noise.changedDrift`](../../LevyIntegration/Fubini/Truncation.lean#L28)

## [Fubini](../../LevyIntegration/Fubini.lean)

Collects the imports for this topic.


## [KernelFubini.Bounded](../../LevyIntegration/KernelFubini/Bounded.lean)

Bounded multipliers without first moments of the large jumps.

- **Results** · [`Noise.KernelModel.admissible_one`](../../LevyIntegration/KernelFubini/Bounded.lean#L25) · [`Noise.KernelModel.Admissible.bounded`](../../LevyIntegration/KernelFubini/Bounded.lean#L35) · [`Noise.KernelModel.bounded_correction`](../../LevyIntegration/KernelFubini/Bounded.lean#L49) · [`Noise.KernelModel.integral_of_bounded`](../../LevyIntegration/KernelFubini/Bounded.lean#L68)

## [KernelFubini.Envelope](../../LevyIntegration/KernelFubini/Envelope.lean)

Stochastic Fubini under one admissible predictable envelope.

- **Results** · [`Noise.KernelModel.fubini_of_envelope`](../../LevyIntegration/KernelFubini/Envelope.lean#L32) · [`Noise.KernelModel.daniell_fubini`](../../LevyIntegration/KernelFubini/Envelope.lean#L63) · [`Noise.MixedBasis.fubini_of_admissible`](../../LevyIntegration/KernelFubini/Envelope.lean#L72)

## [KernelFubini.Exchange](../../LevyIntegration/KernelFubini/Exchange.lean)

Stochastic Fubini with predictable drift, diffusion and jump kernel.

- **Results** · [`Noise.KernelModel.fubini`](../../LevyIntegration/KernelFubini/Exchange.lean#L46) · [`Noise.KernelModel.local_fubini`](../../LevyIntegration/KernelFubini/Exchange.lean#L87)
- **Definitions and types** · [`Noise.KernelModel.FubiniConditions`](../../LevyIntegration/KernelFubini/Exchange.lean#L29)

## [KernelFubini.Joint](../../LevyIntegration/KernelFubini/Joint.lean)

Joint predictability of scaled fields and marks.

- **Results** · [`Noise.JointPredictable.mul_left`](../../LevyIntegration/KernelFubini/Joint.lean#L22) · [`Noise.JointPredictable.scaleMark`](../../LevyIntegration/KernelFubini/Joint.lean#L27) · [`Noise.integral_scaleMark`](../../LevyIntegration/KernelFubini/Joint.lean#L35) · [`Noise.integral_mul_field`](../../LevyIntegration/KernelFubini/Joint.lean#L41) · [`Noise.JointPredictable.drift_fubini`](../../LevyIntegration/KernelFubini/Joint.lean#L46)

## [KernelFubini.Multiplier](../../LevyIntegration/KernelFubini/Multiplier.lean)

Fubini for bounded parameter-dependent multipliers.

- **Results** · [`Noise.KernelModel.fubini_of_compensated_norms`](../../LevyIntegration/KernelFubini/Multiplier.lean#L28) · [`Noise.KernelModel.fubini_of_bounded`](../../LevyIntegration/KernelFubini/Multiplier.lean#L75)

## [KernelFubini.Sample](../../LevyIntegration/KernelFubini/Sample.lean)

Large jumps under pathwise sample integrability.

- **Results** · [`Noise.KernelModel.sample_exchange`](../../LevyIntegration/KernelFubini/Sample.lean#L30) · [`Noise.KernelModel.drift_prod`](../../LevyIntegration/KernelFubini/Sample.lean#L59) · [`Noise.KernelModel.integral_bound`](../../LevyIntegration/KernelFubini/Sample.lean#L71)

## [KernelFubini.Spatial](../../LevyIntegration/KernelFubini/Spatial.lean)

Stochastic Fubini on the target spatial space.

- **Results** · [`Spatial.JointPredictable.section_predictable`](../../LevyIntegration/KernelFubini/Spatial.lean#L37) · [`Spatial.JointPredictable.integral`](../../LevyIntegration/KernelFubini/Spatial.lean#L42) · [`Spatial.Transport.pull_joint`](../../LevyIntegration/KernelFubini/Spatial.lean#L53) · [`Spatial.Transport.pull_integral`](../../LevyIntegration/KernelFubini/Spatial.lean#L67) · [`Spatial.Transport.Represents.fubini_of_envelope`](../../LevyIntegration/KernelFubini/Spatial.lean#L76) · [`Spatial.Transport.Represents.daniell_fubini`](../../LevyIntegration/KernelFubini/Spatial.lean#L94) · [`Spatial.Transport.fubini_of_envelope`](../../LevyIntegration/KernelFubini/Spatial.lean#L108)
- **Definitions and types** · [`Spatial.JointPredictable`](../../LevyIntegration/KernelFubini/Spatial.lean#L32)

## [KernelFubini.Split](../../LevyIntegration/KernelFubini/Split.lean)

Changing the jump truncation under pathwise integrability.

- **Results** · [`Noise.RealPredictable.split_integrable`](../../LevyIntegration/KernelFubini/Split.lean#L21) · [`Noise.LocalCompensated.change_truncation_of_correction`](../../LevyIntegration/KernelFubini/Split.lean#L52) · [`Noise.LocalCompensated.change_truncation`](../../LevyIntegration/KernelFubini/Split.lean#L75)

## [KernelFubini.Truncation](../../LevyIntegration/KernelFubini/Truncation.lean)

Predictable truncations for varying jump kernels.

- **Results** · [`Noise.KernelModel.canonical_truncation`](../../LevyIntegration/KernelFubini/Truncation.lean#L36) · [`Noise.KernelModel.adjusted_clipped`](../../LevyIntegration/KernelFubini/Truncation.lean#L39) · [`Noise.KernelModel.Truncation.adjusted_predictable`](../../LevyIntegration/KernelFubini/Truncation.lean#L43) · [`Noise.KernelModel.Truncation.identity`](../../LevyIntegration/KernelFubini/Truncation.lean#L46) · [`Noise.KernelModel.scale_difference`](../../LevyIntegration/KernelFubini/Truncation.lean#L59) · [`Noise.KernelModel.Truncation.drift_integral`](../../LevyIntegration/KernelFubini/Truncation.lean#L63) · [`Noise.KernelModel.Truncation.integral_of_correction`](../../LevyIntegration/KernelFubini/Truncation.lean#L76) · [`Noise.KernelModel.Truncation.integral`](../../LevyIntegration/KernelFubini/Truncation.lean#L95) · [`Noise.KernelModel.Truncation.integral_L2`](../../LevyIntegration/KernelFubini/Truncation.lean#L107)
- **Definitions and types** · [`Noise.KernelModel.Truncation`](../../LevyIntegration/KernelFubini/Truncation.lean#L28) · [`Noise.KernelModel.adjusted`](../../LevyIntegration/KernelFubini/Truncation.lean#L33)

## [KernelFubini](../../LevyIntegration/KernelFubini.lean)

Stochastic Fubini for predictable kernels and admissible spatial envelopes.
