# Integral processes, stopping and marked jumps

[All topics](../../README.md#complete-declaration-index)

Names omit the leading `LevyIntegration.` namespace. Links open the declaration in its source file.

## [Marked.Algebra](../../LevyIntegration/Marked/Algebra.lean)

Linearity and compensation on events of finite pathwise energy.

- **Results** · [`Noise.RealPredictable.square_iff`](../../LevyIntegration/Marked/Algebra.lean#L20) · [`Noise.RealPredictable.square_path_iff`](../../LevyIntegration/Marked/Algebra.lean#L30) · [`Noise.LocalCompensated.sub`](../../LevyIntegration/Marked/Algebra.lean#L39) · [`Noise.LocalCompensated.eq_centered`](../../LevyIntegration/Marked/Algebra.lean#L74)

## [Marked.Clock](../../LevyIntegration/Marked/Clock.lean)

Predictable clocks for arbitrary real-valued mark fields.

- **Results** · [`Noise.RealPredictable.markOn`](../../LevyIntegration/Marked/Clock.lean#L26) · [`Noise.RealPredictable.markDensity`](../../LevyIntegration/Marked/Clock.lean#L39) · [`Noise.RealPredictable.markMass`](../../LevyIntegration/Marked/Clock.lean#L47) · [`Noise.RealPredictable.mass_eq`](../../LevyIntegration/Marked/Clock.lean#L51) · [`Noise.RealPredictable.past_markDensity`](../../LevyIntegration/Marked/Clock.lean#L56) · [`Noise.RealPredictable.mark_clock`](../../LevyIntegration/Marked/Clock.lean#L74) · [`Noise.RealPredictable.markRegion`](../../LevyIntegration/Marked/Clock.lean#L86) · [`Noise.RealPredictable.markClip`](../../LevyIntegration/Marked/Clock.lean#L106) · [`Noise.RealPredictable.markClip_eq`](../../LevyIntegration/Marked/Clock.lean#L111) · [`Noise.RealPredictable.markClip_mass`](../../LevyIntegration/Marked/Clock.lean#L117) · [`Noise.RealPredictable.markClip_le`](../../LevyIntegration/Marked/Clock.lean#L129) · [`Noise.RealPredictable.markClip_finite`](../../LevyIntegration/Marked/Clock.lean#L136)
- **Definitions and types** · [`Noise.markOn`](../../LevyIntegration/Marked/Clock.lean#L23) · [`Noise.markDensity`](../../LevyIntegration/Marked/Clock.lean#L33) · [`Noise.markMass`](../../LevyIntegration/Marked/Clock.lean#L36) · [`Noise.markRegion`](../../LevyIntegration/Marked/Clock.lean#L83) · [`Noise.markClip`](../../LevyIntegration/Marked/Clock.lean#L103)

## [Marked.Correction](../../LevyIntegration/Marked/Correction.lean)

The defect of additivity of canonical truncation.

- **Results** · [`Noise.RealPredictable.defect`](../../LevyIntegration/Marked/Correction.lean#L22) · [`Noise.RealPredictable.defect_bound`](../../LevyIntegration/Marked/Correction.lean#L26) · [`Noise.RealPredictable.defect_finite`](../../LevyIntegration/Marked/Correction.lean#L38) · [`Noise.RealPredictable.defect_integrable`](../../LevyIntegration/Marked/Correction.lean#L46) · [`Noise.defect_raw`](../../LevyIntegration/Marked/Correction.lean#L54) · [`Noise.MarkedJump.sub`](../../LevyIntegration/Marked/Correction.lean#L64)
- **Definitions and types** · [`Noise.markDefect`](../../LevyIntegration/Marked/Correction.lean#L20)

## [Marked.Cutoff](../../LevyIntegration/Marked/Cutoff.lean)

Quadratic sums for a truncated mark and its finite variation compensator.

- **Results** · [`Noise.RealPredictable.variation_measurable`](../../LevyIntegration/Marked/Cutoff.lean#L27) · [`Noise.RealPredictable.variation_uniform`](../../LevyIntegration/Marked/Cutoff.lean#L36) · [`Noise.retain_clipped`](../../LevyIntegration/Marked/Cutoff.lean#L52) · [`Noise.jumpApprox_eq`](../../LevyIntegration/Marked/Cutoff.lean#L61) · [`Noise.RealPredictable.clipped_second`](../../LevyIntegration/Marked/Cutoff.lean#L74) · [`Noise.RealPredictable.approx_prefix`](../../LevyIntegration/Marked/Cutoff.lean#L79)
- **Definitions and types** · [`Noise.markVariation`](../../LevyIntegration/Marked/Cutoff.lean#L21) · [`Noise.jumpApprox`](../../LevyIntegration/Marked/Cutoff.lean#L24)

## [Marked.Deterministic](../../LevyIntegration/Marked/Deterministic.lean)

Deterministic Poisson marks and future measurability.

- **Results** · [`Noise.deterministic_mark`](../../LevyIntegration/Marked/Deterministic.lean#L23) · [`Noise.MarkedJump.cutoff`](../../LevyIntegration/Marked/Deterministic.lean#L35) · [`Noise.MarkedJump.approx_measurable`](../../LevyIntegration/Marked/Deterministic.lean#L56) · [`Noise.MarkedJump.future_measurable`](../../LevyIntegration/Marked/Deterministic.lean#L64)
- **Definitions and types** · [`Noise.markApprox`](../../LevyIntegration/Marked/Deterministic.lean#L32)

## [Marked.Dominated](../../LevyIntegration/Marked/Dominated.lean)

Dominated convergence for compensated marks with pathwise finite energy.

- **Results** · [`Noise.markCap_limit`](../../LevyIntegration/Marked/Dominated.lean#L23) · [`Noise.LocalCompensated.tendsto`](../../LevyIntegration/Marked/Dominated.lean#L47)

## [Marked.Gluing](../../LevyIntegration/Marked/Gluing.lean)

Patching square-integrable martingales on increasing energy events.

- **Results** · [`Noise.RealPredictable.local_marked_process`](../../LevyIntegration/Marked/Gluing.lean#L22) · [`Noise.local_marked_criterion`](../../LevyIntegration/Marked/Gluing.lean#L87)

## [Marked.Jump](../../LevyIntegration/Marked/Jump.lean)

The canonical small and large jump split for a predictable mark.

- **Results** · [`Noise.RealPredictable.clipped`](../../LevyIntegration/Marked/Jump.lean#L27) · [`Noise.clipped_upTo`](../../LevyIntegration/Marked/Jump.lean#L31) · [`Noise.chi_square_le`](../../LevyIntegration/Marked/Jump.lean#L37) · [`Noise.mark_split`](../../LevyIntegration/Marked/Jump.lean#L43) · [`Noise.clipped_split`](../../LevyIntegration/Marked/Jump.lean#L49) · [`Noise.clipped_finite`](../../LevyIntegration/Marked/Jump.lean#L52) · [`Noise.RealPredictable.largeSum`](../../LevyIntegration/Marked/Jump.lean#L56) · [`Noise.RealPredictable.exists_markedJump`](../../LevyIntegration/Marked/Jump.lean#L68) · [`Noise.MarkedJump.agree`](../../LevyIntegration/Marked/Jump.lean#L74) · [`Noise.MarkedJump.unique`](../../LevyIntegration/Marked/Jump.lean#L80) · [`Noise.MarkedJump.measurable`](../../LevyIntegration/Marked/Jump.lean#L83) · [`Noise.MarkedJump.congr`](../../LevyIntegration/Marked/Jump.lean#L86) · [`Noise.MarkedJump.cap_bound`](../../LevyIntegration/Marked/Jump.lean#L90) · [`Noise.LocalMarkCondition.small`](../../LevyIntegration/Marked/Jump.lean#L103) · [`Noise.largeSum_upTo`](../../LevyIntegration/Marked/Jump.lean#L108)
- **Definitions and types** · [`Noise.clipped`](../../LevyIntegration/Marked/Jump.lean#L22) · [`Noise.largeSum`](../../LevyIntegration/Marked/Jump.lean#L24) · [`Noise.MarkedJump`](../../LevyIntegration/Marked/Jump.lean#L63) · [`Noise.LocalMarkCondition`](../../LevyIntegration/Marked/Jump.lean#L100)

## [Marked.Large](../../LevyIntegration/Marked/Large.lean)

Finite variation part and the observed large jumps.

- **Results** · [`Noise.RealPredictable.large_variation`](../../LevyIntegration/Marked/Large.lean#L21) · [`Noise.RealPredictable.large_hasSum`](../../LevyIntegration/Marked/Large.lean#L38)

## [Marked.Law](../../LevyIntegration/Marked/Law.lean)

Characteristic exponent of a deterministic mark transformation.

- **Results** · [`Noise.MarkedJump.phase_deterministic`](../../LevyIntegration/Marked/Law.lean#L22)

## [Marked.Local](../../LevyIntegration/Marked/Local.lean)

Compensated integration with pathwise square-integrable marks.

- **Results** · [`Noise.CompensatedL2.localCompensated`](../../LevyIntegration/Marked/Local.lean#L30) · [`Noise.LocalCompensated.unique`](../../LevyIntegration/Marked/Local.lean#L35) · [`Noise.LocalCompensated.congr`](../../LevyIntegration/Marked/Local.lean#L38) · [`Noise.LocalCompensated.agree`](../../LevyIntegration/Marked/Local.lean#L42) · [`Noise.cutSquare_le`](../../LevyIntegration/Marked/Local.lean#L51) · [`Noise.RealPredictable.exists_localCompensated`](../../LevyIntegration/Marked/Local.lean#L54)
- **Definitions and types** · [`Noise.LocalCompensated`](../../LevyIntegration/Marked/Local.lean#L24)

## [Marked.Localization](../../LevyIntegration/Marked/Localization.lean)

Removing all expectation bounds in the marked quadratic variation formula.

- **Results** · [`Noise.RealPredictable.markedJump_of_compensated`](../../LevyIntegration/Marked/Localization.lean#L21) · [`Noise.marked_agree_until`](../../LevyIntegration/Marked/Localization.lean#L34) · [`Noise.RealPredictable.marked_grid`](../../LevyIntegration/Marked/Localization.lean#L51)

## [Marked.Martingale](../../LevyIntegration/Marked/Martingale.lean)

Local square martingales for finite pathwise mark energy.

- **Results** · [`Noise.IsLocalMarkedIntegral.compensated`](../../LevyIntegration/Marked/Martingale.lean#L25) · [`Noise.IsLocalMarkedIntegral.square_martingale`](../../LevyIntegration/Marked/Martingale.lean#L33) · [`Noise.IsLocalMarkedIntegral.localizing`](../../LevyIntegration/Marked/Martingale.lean#L41) · [`Noise.RealPredictable.stop_square`](../../LevyIntegration/Marked/Martingale.lean#L48) · [`Noise.IsLocalMarkedIntegral.locally_square_martingale`](../../LevyIntegration/Marked/Martingale.lean#L64)
- **Definitions and types** · [`Noise.markTimeBudget`](../../LevyIntegration/Marked/Martingale.lean#L38)

## [Marked.Orthogonal](../../LevyIntegration/Marked/Orthogonal.lean)

Common localization of Gaussian and marked martingales.

- **Results** · [`Noise.GaussianWhite.IsProcess.joint_local`](../../LevyIntegration/Marked/Orthogonal.lean#L27)

## [Marked.Paths](../../LevyIntegration/Marked/Paths.lean)

The uncompensated sums and the jumps of the canonical process.

- **Results** · [`Noise.markUpTo_twice`](../../LevyIntegration/Marked/Paths.lean#L24) · [`Noise.RealPredictable.large_adapted`](../../LevyIntegration/Marked/Paths.lean#L32) · [`Noise.RealPredictable.large_paths`](../../LevyIntegration/Marked/Paths.lean#L40) · [`Noise.RealPredictable.markedJump_process`](../../LevyIntegration/Marked/Paths.lean#L82)
- **Definitions and types** · [`Noise.largeProcess`](../../LevyIntegration/Marked/Paths.lean#L20)

## [Marked.Process](../../LevyIntegration/Marked/Process.lean)

Càdlàg local compensated integrals for general predictable marks.

- **Results** · [`Noise.markMass_upTo_le`](../../LevyIntegration/Marked/Process.lean#L24) · [`Noise.RealPredictable.markClip_before`](../../LevyIntegration/Marked/Process.lean#L31) · [`Noise.rightContinuous_agree_until`](../../LevyIntegration/Marked/Process.lean#L39) · [`Noise.RealPredictable.markClip_consistent`](../../LevyIntegration/Marked/Process.lean#L55) · [`Noise.IsLocalMarkedIntegral.value`](../../LevyIntegration/Marked/Process.lean#L75)
- **Definitions and types** · [`Noise.LocalMarkEnergy`](../../LevyIntegration/Marked/Process.lean#L21)

## [Marked.Reverse](../../LevyIntegration/Marked/Reverse.lean)

Quantitative reverse compensation for bounded nonnegative marks.

- **Results** · [`Noise.eNorm_integral_nonneg_eq`](../../LevyIntegration/Marked/Reverse.lean#L38) · [`Noise.RealPredictable.reverse_unit`](../../LevyIntegration/Marked/Reverse.lean#L47) · [`Noise.RealPredictable.reverse_cap`](../../LevyIntegration/Marked/Reverse.lean#L77) · [`Noise.cutSquare_le_one`](../../LevyIntegration/Marked/Reverse.lean#L103) · [`Noise.RealPredictable.reverse_square`](../../LevyIntegration/Marked/Reverse.lean#L106)
- **Private proofs** · [`Noise.tail_le`](../../LevyIntegration/Marked/Reverse.lean#L20)

## [Marked.Sample](../../LevyIntegration/Marked/Sample.lean)

Pathwise compensation and the actual sums of squared marks.

- **Results** · [`Noise.markSquare_meas`](../../LevyIntegration/Marked/Sample.lean#L26) · [`Noise.cutSquare_meas`](../../LevyIntegration/Marked/Sample.lean#L27) · [`Noise.markSquare_zero`](../../LevyIntegration/Marked/Sample.lean#L30) · [`Noise.cutSquare_zero`](../../LevyIntegration/Marked/Sample.lean#L31) · [`Noise.RealPredictable.markClip_exact`](../../LevyIntegration/Marked/Sample.lean#L33) · [`Noise.RealPredictable.sample_finite`](../../LevyIntegration/Marked/Sample.lean#L45) · [`Noise.RealPredictable.sample_integrable`](../../LevyIntegration/Marked/Sample.lean#L57) · [`Noise.cutSquare_count`](../../LevyIntegration/Marked/Sample.lean#L63) · [`Noise.RealPredictable.retained_integrable`](../../LevyIntegration/Marked/Sample.lean#L74) · [`Noise.RealPredictable.sample_square`](../../LevyIntegration/Marked/Sample.lean#L81)
- **Definitions and types** · [`Noise.markSquare`](../../LevyIntegration/Marked/Sample.lean#L23) · [`Noise.cutSquare`](../../LevyIntegration/Marked/Sample.lean#L24)

## [Marked.Stopping](../../LevyIntegration/Marked/Stopping.lean)

Stopping of compensated integrals for general predictable marks.

- **Results** · [`Noise.markUpTo_stop`](../../LevyIntegration/Marked/Stopping.lean#L24) · [`Noise.LocalMarkEnergy.stop`](../../LevyIntegration/Marked/Stopping.lean#L28) · [`Noise.IsLocalMarkedIntegral.energy`](../../LevyIntegration/Marked/Stopping.lean#L36) · [`Noise.IsLocalMarkedIntegral.value_countable`](../../LevyIntegration/Marked/Stopping.lean#L39) · [`Noise.IsLocalMarkedIntegral.stopped_value`](../../LevyIntegration/Marked/Stopping.lean#L52) · [`Noise.IsLocalMarkedIntegral.congr`](../../LevyIntegration/Marked/Stopping.lean#L71) · [`Noise.IsLocalMarkedIntegral.of_values`](../../LevyIntegration/Marked/Stopping.lean#L79) · [`Noise.IsLocalMarkedIntegral.zero`](../../LevyIntegration/Marked/Stopping.lean#L87) · [`Noise.IsLocalMarkedIntegral.stopped`](../../LevyIntegration/Marked/Stopping.lean#L93) · [`Noise.IsLocalMarkedIntegral.indicator_stopped`](../../LevyIntegration/Marked/Stopping.lean#L99)

## [Marked.Upper](../../LevyIntegration/Marked/Upper.lean)

Continuity bounds for raw and compensated Poisson sums.

- **Results** · [`Noise.markCap_mono`](../../LevyIntegration/Marked/Upper.lean#L26) · [`Noise.RealPredictable.clip_cap`](../../LevyIntegration/Marked/Upper.lean#L31) · [`Noise.LocalCompensated.cap_bound`](../../LevyIntegration/Marked/Upper.lean#L44) · [`Noise.RealPredictable.large_bound`](../../LevyIntegration/Marked/Upper.lean#L68) · [`Noise.RealPredictable.large_cap`](../../LevyIntegration/Marked/Upper.lean#L91)
- **Definitions and types** · [`Noise.capNorm`](../../LevyIntegration/Marked/Upper.lean#L21) · [`Noise.markCap`](../../LevyIntegration/Marked/Upper.lean#L23)

## [Marked.Variation](../../LevyIntegration/Marked/Variation.lean)

Quadratic variation in the presence of an arbitrary continuous summand.

- **Results** · [`Noise.RealPredictable.grid_with_compensated`](../../LevyIntegration/Marked/Variation.lean#L44)
- **Private proofs** · [`Noise.approx_grid`](../../LevyIntegration/Marked/Variation.lean#L21)

## [Marked](../../LevyIntegration/Marked.lean)

Predictable mark transformations, local compensation and quadratic variation.


## [Process.Adapted](../../LevyIntegration/Process/Adapted.lean)

Adapted approximants, integrals up to a time and integral processes.

- **Results** · [`Noise.Predictable.measurable_upTo`](../../LevyIntegration/Process/Adapted.lean#L27) · [`Noise.adapted_sum`](../../LevyIntegration/Process/Adapted.lean#L53) · [`Noise.Predictable.approx_adapted`](../../LevyIntegration/Process/Adapted.lean#L127) · [`Noise.IsIntegral.adapted_at`](../../LevyIntegration/Process/Adapted.lean#L152) · [`Noise.IsIntegralProcess.adapted`](../../LevyIntegration/Process/Adapted.lean#L165)
- **Private proofs** · [`Noise.mark_coordinate`](../../LevyIntegration/Process/Adapted.lean#L84) · [`Noise.adapted_sample`](../../LevyIntegration/Process/Adapted.lean#L95)

## [Process.Approximation](../../LevyIntegration/Process/Approximation.lean)

Capped times and decreasing finite-valued stopping-time approximations.

- **Results** · [`Noise.capTime_coe`](../../LevyIntegration/Process/Approximation.lean#L27) · [`Noise.capTime_le`](../../LevyIntegration/Process/Approximation.lean#L33) · [`Noise.capTime_mono`](../../LevyIntegration/Process/Approximation.lean#L36) · [`Noise.capTime_eq_measurable`](../../LevyIntegration/Process/Approximation.lean#L40) · [`Noise.le_upper`](../../LevyIntegration/Process/Approximation.lean#L56) · [`Noise.upper_antitone`](../../LevyIntegration/Process/Approximation.lean#L64) · [`Noise.upper_stopping`](../../LevyIntegration/Process/Approximation.lean#L67) · [`Noise.upper_finite`](../../LevyIntegration/Process/Approximation.lean#L93) · [`Noise.upper_tendsto`](../../LevyIntegration/Process/Approximation.lean#L111)
- **Definitions and types** · [`Noise.capTime`](../../LevyIntegration/Process/Approximation.lean#L25) · [`Noise.upper`](../../LevyIntegration/Process/Approximation.lean#L52)

## [Process.Cadlag](../../LevyIntegration/Process/Cadlag.lean)

Adapted càdlàg versions, indistinguishability and simultaneous-in-time stopping for each fixed stopping time.

- **Results** · [`Noise.IsIntegralProcess.indistinguishable`](../../LevyIntegration/Process/Cadlag.lean#L28) · [`Noise.LocallyAdmissible.exists_cadlag_limit`](../../LevyIntegration/Process/Cadlag.lean#L45) · [`Noise.rightContinuous_capTime`](../../LevyIntegration/Process/Cadlag.lean#L83) · [`Noise.IsIntegralProcess.stopped_indistinguishable`](../../LevyIntegration/Process/Cadlag.lean#L104) · [`Noise.LocallyAdmissible.exists_cadlag`](../../LevyIntegration/Process/Cadlag.lean#L116) · [`Noise.LocallyAdmissible.exists_cadlag_stopped`](../../LevyIntegration/Process/Cadlag.lean#L122)

## [Process.Canonical](../../LevyIntegration/Process/Canonical.lean)

Canonical components of the jump integral.

- **Results** · [`Noise.canonical_sum`](../../LevyIntegration/Process/Canonical.lean#L36) · [`Noise.Predictable.smallMark`](../../LevyIntegration/Process/Canonical.lean#L42) · [`Noise.transform_upTo`](../../LevyIntegration/Process/Canonical.lean#L46) · [`Noise.smallMark_upTo`](../../LevyIntegration/Process/Canonical.lean#L54) · [`Noise.largePart_eq`](../../LevyIntegration/Process/Canonical.lean#L58) · [`Noise.smallPart_stopped`](../../LevyIntegration/Process/Canonical.lean#L64) · [`Noise.smallMark_second`](../../LevyIntegration/Process/Canonical.lean#L78) · [`Noise.IsIntegralProcess.compensated_small`](../../LevyIntegration/Process/Canonical.lean#L83) · [`Noise.IsIntegralProcess.small_martingale`](../../LevyIntegration/Process/Canonical.lean#L96) · [`Noise.IsIntegralProcess.small_zero`](../../LevyIntegration/Process/Canonical.lean#L109) · [`Noise.IsIntegralProcess.small_local_martingale`](../../LevyIntegration/Process/Canonical.lean#L124)
- **Definitions and types** · [`Noise.driftPart`](../../LevyIntegration/Process/Canonical.lean#L24) · [`Noise.largePart`](../../LevyIntegration/Process/Canonical.lean#L27) · [`Noise.smallMark`](../../LevyIntegration/Process/Canonical.lean#L30) · [`Noise.smallPart`](../../LevyIntegration/Process/Canonical.lean#L33)
- **Private proofs** · [`Noise.small_eq`](../../LevyIntegration/Process/Canonical.lean#L70)

## [Process.CharacteristicClock](../../LevyIntegration/Process/CharacteristicClock.lean)

Localization by the cumulative Lévy characteristic.

- **Results** · [`Noise.past_characteristic`](../../LevyIntegration/Process/CharacteristicClock.lean#L24) · [`Noise.le_characteristicTime`](../../LevyIntegration/Process/CharacteristicClock.lean#L40) · [`Noise.Predictable.characteristicTime`](../../LevyIntegration/Process/CharacteristicClock.lean#L44) · [`Noise.LocallyAdmissible.characteristicTime`](../../LevyIntegration/Process/CharacteristicClock.lean#L48) · [`Noise.mass_upTo_le`](../../LevyIntegration/Process/CharacteristicClock.lean#L56) · [`Noise.mass_stopAt_le`](../../LevyIntegration/Process/CharacteristicClock.lean#L61) · [`Noise.admissible_stopped`](../../LevyIntegration/Process/CharacteristicClock.lean#L80)
- **Definitions and types** · [`Noise.characteristicTime`](../../LevyIntegration/Process/CharacteristicClock.lean#L21)

## [Process.Clock](../../LevyIntegration/Process/Clock.lean)

Stopping times from space–time mass.

- **Results** · [`past_mono_time`](../../LevyIntegration/Process/Clock.lean#L32) · [`le_budgetStop`](../../LevyIntegration/Process/Clock.lean#L37) · [`budgetStop_stopping`](../../LevyIntegration/Process/Clock.lean#L60) · [`le_budgetTime`](../../LevyIntegration/Process/Clock.lean#L70) · [`budgetTime_stopping`](../../LevyIntegration/Process/Clock.lean#L74) · [`budgetTime_localizing`](../../LevyIntegration/Process/Clock.lean#L79)
- **Definitions and types** · [`budgetStop`](../../LevyIntegration/Process/Clock.lean#L25) · [`budgetTime`](../../LevyIntegration/Process/Clock.lean#L29)

## [Process.CutoffPaths](../../LevyIntegration/Process/CutoffPaths.lean)

Almost sure càdlàg paths of the cutoff processes.

- **Results** · [`Noise.LocallyAdmissible.approx_cadlag`](../../LevyIntegration/Process/CutoffPaths.lean#L95) · [`Noise.LocallyAdmissible.approx_isCadlag`](../../LevyIntegration/Process/CutoffPaths.lean#L117)
- **Private proofs** · [`Noise.time_cadlag`](../../LevyIntegration/Process/CutoffPaths.lean#L23) · [`Noise.cutoff_cadlag`](../../LevyIntegration/Process/CutoffPaths.lean#L61)
- **Private definitions** · [`Noise.restrictTime`](../../LevyIntegration/Process/CutoffPaths.lean#L20)

## [Process.Integral](../../LevyIntegration/Process/Integral.lean)

Passing from countably valued times to the stopped integral identity for right-continuous versions.

- **Results** · [`Noise.IsIntegralProcess.stopped_countable`](../../LevyIntegration/Process/Integral.lean#L24) · [`Noise.IsIntegralProcess.stopped_limit`](../../LevyIntegration/Process/Integral.lean#L77) · [`Noise.IsIntegralProcess.stopped`](../../LevyIntegration/Process/Integral.lean#L99)
- **Private proofs** · [`Noise.abs_cutoff_sub_le`](../../LevyIntegration/Process/Integral.lean#L42) · [`Noise.cutoff_sub_tendsto`](../../LevyIntegration/Process/Integral.lean#L51)

## [Process.Interval](../../LevyIntegration/Process/Interval.lean)

Predictable stochastic intervals and the integral identity before a stopping time. [J](../../README.md#ref-j)

- **Results** · [`Noise.predictable_stochastic_interval`](../../LevyIntegration/Process/Interval.lean#L23) · [`Noise.Predictable.stopAt`](../../LevyIntegration/Process/Interval.lean#L48) · [`Noise.LocallyAdmissible.stopAt`](../../LevyIntegration/Process/Interval.lean#L64) · [`Noise.upTo_stopAt`](../../LevyIntegration/Process/Interval.lean#L74) · [`Noise.IsIntegralProcess.before_stop`](../../LevyIntegration/Process/Interval.lean#L84)
- **Definitions and types** · [`Noise.stopAt`](../../LevyIntegration/Process/Interval.lean#L45)

## [Process.JumpSquare](../../LevyIntegration/Process/JumpSquare.lean)

Almost surely finite sums of squared transformed jumps.

- **Results** · [`Noise.Predictable.jump_square`](../../LevyIntegration/Process/JumpSquare.lean#L29) · [`Noise.jumpSquare_eq`](../../LevyIntegration/Process/JumpSquare.lean#L47) · [`Noise.LocallyAdmissible.jumpSquare_aemeasurable`](../../LevyIntegration/Process/JumpSquare.lean#L53) · [`Noise.jumpSquare_stopped`](../../LevyIntegration/Process/JumpSquare.lean#L58) · [`Noise.retained_square`](../../LevyIntegration/Process/JumpSquare.lean#L63)
- **Definitions and types** · [`Noise.jumpSquare`](../../LevyIntegration/Process/JumpSquare.lean#L44)
- **Private proofs** · [`Noise.square_bound`](../../LevyIntegration/Process/JumpSquare.lean#L19)

## [Process.LeftLimit](../../LevyIntegration/Process/LeftLimit.lean)

Predictable evaluation at the left limit via a dense grid.

- **Results** · [`leftEval_eq_of_tendsto`](../../LevyIntegration/Process/LeftLimit.lean#L57) · [`leftEval_eq_leftLim`](../../LevyIntegration/Process/LeftLimit.lean#L63) · [`Noise.leftEval_predictable`](../../LevyIntegration/Process/LeftLimit.lean#L69) · [`Noise.leftEval_measurable`](../../LevyIntegration/Process/LeftLimit.lean#L110) · [`Noise.leftMark_predictable`](../../LevyIntegration/Process/LeftLimit.lean#L121)
- **Definitions and types** · [`pastGrid`](../../LevyIntegration/Process/LeftLimit.lean#L21) · [`leftEval`](../../LevyIntegration/Process/LeftLimit.lean#L53) · [`Noise.leftMark`](../../LevyIntegration/Process/LeftLimit.lean#L118)
- **Private proofs** · [`pastGrid_tendsto`](../../LevyIntegration/Process/LeftLimit.lean#L26)

## [Process.Marked](../../LevyIntegration/Process/Marked.lean)

Time and stopping restrictions, adaptedness and one-sided limits.

- **Results** · [`rawPath_limits`](../../LevyIntegration/Process/Marked.lean#L27) · [`rawPath_cadlag`](../../LevyIntegration/Process/Marked.lean#L46) · [`Noise.RealPredictable.markStop`](../../LevyIntegration/Process/Marked.lean#L61) · [`Noise.RealPredictable.markUpTo`](../../LevyIntegration/Process/Marked.lean#L78) · [`Noise.markUpTo_retain`](../../LevyIntegration/Process/Marked.lean#L88) · [`Noise.RealPredictable.measurable_markUpTo`](../../LevyIntegration/Process/Marked.lean#L96) · [`Noise.RealPredictable.raw_adapted`](../../LevyIntegration/Process/Marked.lean#L125) · [`Noise.RealPredictable.centered_adapted`](../../LevyIntegration/Process/Marked.lean#L132) · [`Noise.centered_path`](../../LevyIntegration/Process/Marked.lean#L141) · [`Noise.centered_right`](../../LevyIntegration/Process/Marked.lean#L150) · [`Noise.centered_left`](../../LevyIntegration/Process/Marked.lean#L160)
- **Definitions and types** · [`rawPath`](../../LevyIntegration/Process/Marked.lean#L24) · [`Noise.markStop`](../../LevyIntegration/Process/Marked.lean#L55) · [`Noise.markUpTo`](../../LevyIntegration/Process/Marked.lean#L58)

## [Process.MarkedDominated](../../LevyIntegration/Process/MarkedDominated.lean)

Mean-square convergence for dominated compensated integrands.

- **Results** · [`Noise.mark_moment_mono`](../../LevyIntegration/Process/MarkedDominated.lean#L17) · [`Noise.mark_first_mono`](../../LevyIntegration/Process/MarkedDominated.lean#L31) · [`Noise.CompensatedL2.dominated_limit`](../../LevyIntegration/Process/MarkedDominated.lean#L40)

## [Process.MarkedKernel](../../LevyIntegration/Process/MarkedKernel.lean)

Deterministic kernels, Campbell’s identity and the first-moment representation.

- **Results** · [`Noise.kernel_predictable`](../../LevyIntegration/Process/MarkedKernel.lean#L18) · [`Noise.kernel_first`](../../LevyIntegration/Process/MarkedKernel.lean#L27) · [`Noise.kernel_second`](../../LevyIntegration/Process/MarkedKernel.lean#L33) · [`Noise.kernel_sample`](../../LevyIntegration/Process/MarkedKernel.lean#L40) · [`Noise.CompensatedL2.eq_centered`](../../LevyIntegration/Process/MarkedKernel.lean#L57) · [`Noise.CompensatedL2.eq_centered_kernel`](../../LevyIntegration/Process/MarkedKernel.lean#L67)

## [Process.MarkedLimit](../../LevyIntegration/Process/MarkedLimit.lean)

Uniform convergence in probability, càdlàg modification and jump identification.

- **Results** · [`Noise.RealPredictable.markCutoff_ucp`](../../LevyIntegration/Process/MarkedLimit.lean#L38) · [`Noise.sliceValue_eventually_retain`](../../LevyIntegration/Process/MarkedLimit.lean#L84) · [`Noise.markUpTo_second`](../../LevyIntegration/Process/MarkedLimit.lean#L93) · [`Noise.RealPredictable.exists_marked_process`](../../LevyIntegration/Process/MarkedLimit.lean#L104)
- **Definitions and types** · [`Noise.markCutoff`](../../LevyIntegration/Process/MarkedLimit.lean#L17)
- **Private proofs** · [`Noise.markStop_first`](../../LevyIntegration/Process/MarkedLimit.lean#L20) · [`Noise.markCutoff_eval`](../../LevyIntegration/Process/MarkedLimit.lean#L28)

## [Process.MarkedLocal](../../LevyIntegration/Process/MarkedLocal.lean)

Locality and uniqueness of integral processes obtained by local agreement.

- **Results** · [`Noise.RealPredictable.marked_locality`](../../LevyIntegration/Process/MarkedLocal.lean#L22) · [`Noise.IsLocalMarkedIntegral.unique`](../../LevyIntegration/Process/MarkedLocal.lean#L56) · [`Noise.RealPredictable.local_of_L2`](../../LevyIntegration/Process/MarkedLocal.lean#L76) · [`Noise.IsLocalMarkedIntegral.of_eventually`](../../LevyIntegration/Process/MarkedLocal.lean#L87)
- **Definitions and types** · [`Noise.IsLocalMarkedIntegral`](../../LevyIntegration/Process/MarkedLocal.lean#L45)

## [Process.MarkedMartingale](../../LevyIntegration/Process/MarkedMartingale.lean)

The martingale property for arbitrary square-integrable predictable marks.

- **Results** · [`Noise.RealPredictable.marked_martingale`](../../LevyIntegration/Process/MarkedMartingale.lean#L20)

## [Process.Maximal](../../LevyIntegration/Process/Maximal.lean)

A maximal probability bound from stopped estimates on finite grids and right continuity.

- **Results** · [`Noise.maximal_lt`](../../LevyIntegration/Process/Maximal.lean#L77)
- **Private proofs** · [`Noise.crossing_time`](../../LevyIntegration/Process/Maximal.lean#L22)

## [Process.StoppedGap](../../LevyIntegration/Process/StoppedGap.lean)

A probability bound for differences of stopped approximants.

- **Results** · [`Noise.cutoff_tail`](../../LevyIntegration/Process/StoppedGap.lean#L47)
- **Private proofs** · [`Noise.cutoff_gap_mono`](../../LevyIntegration/Process/StoppedGap.lean#L23)

## [Process.StoppedValue](../../LevyIntegration/Process/StoppedValue.lean)

The terminal identity at almost surely finite stopping times, including the bounded case. [ZBH](../../README.md#ref-zbh)

- **Results** · [`Noise.upTo_stopAt_of_le`](../../LevyIntegration/Process/StoppedValue.lean#L23) · [`Noise.LocallyAdmissible.stopAt_finite`](../../LevyIntegration/Process/StoppedValue.lean#L41) · [`Noise.IsIntegralProcess.stoppedValue`](../../LevyIntegration/Process/StoppedValue.lean#L49) · [`Noise.IsIntegralProcess.stoppedValue_of_le`](../../LevyIntegration/Process/StoppedValue.lean#L67)
- **Private proofs** · [`Noise.cover_finite_time`](../../LevyIntegration/Process/StoppedValue.lean#L33)

## [Process.Stopping](../../LevyIntegration/Process/Stopping.lean)

Local admissibility, existence at every deterministic time, uniqueness at fixed times and locality.

- **Results** · [`Noise.Predictable.upTo`](../../LevyIntegration/Process/Stopping.lean#L28) · [`Noise.abs_indicator_le`](../../LevyIntegration/Process/Stopping.lean#L43) · [`Noise.admissible.locally`](../../LevyIntegration/Process/Stopping.lean#L47) · [`Noise.integral_process_exists`](../../LevyIntegration/Process/Stopping.lean#L54) · [`Noise.IsIntegralProcess.locally`](../../LevyIntegration/Process/Stopping.lean#L59) · [`Noise.IsIntegralProcess.unique`](../../LevyIntegration/Process/Stopping.lean#L62) · [`Noise.IsIntegral.locality`](../../LevyIntegration/Process/Stopping.lean#L69)
- **Definitions and types** · [`Noise.upTo`](../../LevyIntegration/Process/Stopping.lean#L25) · [`Noise.LocallyAdmissible`](../../LevyIntegration/Process/Stopping.lean#L39) · [`Noise.IsIntegralProcess`](../../LevyIntegration/Process/Stopping.lean#L51)

## [Process.Sum](../../LevyIntegration/Process/Sum.lean)

Common time restrictions and path properties for sums of processes.

- **Results** · [`Noise.upTo_initial`](../../LevyIntegration/Process/Sum.lean#L21) · [`Noise.rightContinuous_left`](../../LevyIntegration/Process/Sum.lean#L25) · [`Noise.rightContinuous_ae_eq`](../../LevyIntegration/Process/Sum.lean#L37)

## [Process.Tail](../../LevyIntegration/Process/Tail.lean)

Vanishing probability of leaving the localization events.

- **Results** · [`Noise.level_compl_tendsto`](../../LevyIntegration/Process/Tail.lean#L25)

## [Process.Ucp](../../LevyIntegration/Process/Ucp.lean)

The uniform Cauchy property in probability on every bounded time interval. See also [BN](../../README.md#ref-bn).

- **Results** · [`Noise.LocallyAdmissible.cutoff_ucp`](../../LevyIntegration/Process/Ucp.lean#L32)
- **Private proofs** · [`Noise.eval_approx`](../../LevyIntegration/Process/Ucp.lean#L23)

## [Process.Uniform](../../LevyIntegration/Process/Uniform.lean)

Extraction of a locally uniform subsequence and preservation of càdlàg paths.

- **Results** · [`exists_uniform_subseq`](../../LevyIntegration/Process/Uniform.lean#L58) · [`cadlag_of_local_uniform`](../../LevyIntegration/Process/Uniform.lean#L92)
- **Private proofs** · [`uniform_geometric_tail`](../../LevyIntegration/Process/Uniform.lean#L24) · [`strict_dominating`](../../LevyIntegration/Process/Uniform.lean#L47)

## [Process.UniformLimit](../../LevyIntegration/Process/UniformLimit.lean)

Almost sure locally uniform convergence to a specified process.

- **Results** · [`exists_uniform_subseq_of_ucp`](../../LevyIntegration/Process/UniformLimit.lean#L18)

## [Process](../../LevyIntegration/Process.lean)

Time-indexed integrals and localization at stopping times.
