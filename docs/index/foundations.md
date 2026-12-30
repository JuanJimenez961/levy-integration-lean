# Pure jumps, drift, the Daniell criterion and deterministic laws

[All topics](../../README.md#complete-declaration-index)

Names omit the leading `LevyIntegration.` namespace. Links open the declaration in its source file.

## [AdaptedCounts](../../LevyIntegration/AdaptedCounts.lean)

Measurability of past counts, first for finite intensity and then by exhaustion.

- **Results** · [`Noise.adapted_countIn_finite`](../../LevyIntegration/AdaptedCounts.lean#L18) · [`Noise.adapted_countIn`](../../LevyIntegration/AdaptedCounts.lean#L83)

## [Admissible](../../LevyIntegration/Admissible.lean)

Measurability, drift subtraction, bounds on cutoff errors and stability under differences.

- **Results** · [`measurable_χ`](../../LevyIntegration/Admissible.lean#L24) · [`measurable_scaledMoment`](../../LevyIntegration/Admissible.lean#L29) · [`Noise.measurable_drift`](../../LevyIntegration/Admissible.lean#L35) · [`Noise.measurable_characteristic`](../../LevyIntegration/Admissible.lean#L42) · [`abs_χ_le_one`](../../LevyIntegration/Admissible.lean#L46) · [`Noise.drift_integrable`](../../LevyIntegration/Admissible.lean#L70) · [`cutoff_error_le`](../../LevyIntegration/Admissible.lean#L111) · [`Noise.drift_sub`](../../LevyIntegration/Admissible.lean#L121) · [`Noise.characteristic_sub_le`](../../LevyIntegration/Admissible.lean#L139) · [`Noise.admissible_sub`](../../LevyIntegration/Admissible.lean#L174)
- **Private proofs** · [`ofReal_cut_sq`](../../LevyIntegration/Admissible.lean#L52) · [`abs_drift_correction`](../../LevyIntegration/Admissible.lean#L57) · [`abs_cutoff_error`](../../LevyIntegration/Admissible.lean#L87)

## [Algebra.Deterministic](../../LevyIntegration/Algebra/Deterministic.lean)

Deterministic lifts, indicators of finite-volume sets and existence of their basis values.

- **Results** · [`Noise.deterministic_predictable`](../../LevyIntegration/Algebra/Deterministic.lean#L23) · [`Noise.simpleField_set`](../../LevyIntegration/Algebra/Deterministic.lean#L35) · [`Noise.basisValue_exists`](../../LevyIntegration/Algebra/Deterministic.lean#L43) · [`Noise.basis_deterministic_iff`](../../LevyIntegration/Algebra/Deterministic.lean#L50) · [`Noise.exists_basis_deterministic`](../../LevyIntegration/Algebra/Deterministic.lean#L61)
- **Definitions and types** · [`deterministic`](../../LevyIntegration/Algebra/Deterministic.lean#L17)

## [Algebra.Integral](../../LevyIntegration/Algebra/Integral.lean)

Restrictions to predictable regions, finite sums, dominated convergence and countable additivity in probability. [CK](../../README.md#ref-ck)

- **Results** · [`Noise.PredictableRegion.iUnion`](../../LevyIntegration/Algebra/Integral.lean#L32) · [`Noise.predictableRegion_of_measurable`](../../LevyIntegration/Algebra/Integral.lean#L38) · [`Noise.PredictableRegion.indicator`](../../LevyIntegration/Algebra/Integral.lean#L47) · [`Noise.admissible_indicator_of_subset`](../../LevyIntegration/Algebra/Integral.lean#L51) · [`Noise.predictable_finset_sum`](../../LevyIntegration/Algebra/Integral.lean#L59) · [`Noise.integral_finset_sum`](../../LevyIntegration/Algebra/Integral.lean#L69) · [`Noise.IsIntegral.tendsto_of_dominated`](../../LevyIntegration/Algebra/Integral.lean#L82) · [`Noise.integral_countably_additive`](../../LevyIntegration/Algebra/Integral.lean#L133) · [`Noise.isIntegral_integralOn`](../../LevyIntegration/Algebra/Integral.lean#L153) · [`Noise.integralOn_iUnion`](../../LevyIntegration/Algebra/Integral.lean#L159)
- **Definitions and types** · [`Noise.PredictableRegion`](../../LevyIntegration/Algebra/Integral.lean#L27) · [`Noise.integralOn`](../../LevyIntegration/Algebra/Integral.lean#L148)
- **Private proofs** · [`Noise.partial_indicators`](../../LevyIntegration/Algebra/Integral.lean#L96)

## [Algebra.Linear](../../LevyIntegration/Algebra/Linear.lean)

Almost-everywhere congruence and the real linear map to random variables modulo equality almost surely.

- **Results** · [`Noise.IsIntegral.aemeasurable`](../../LevyIntegration/Algebra/Linear.lean#L31) · [`Noise.IsIntegral.congr_ae`](../../LevyIntegration/Algebra/Linear.lean#L38) · [`Noise.admissible_smul`](../../LevyIntegration/Algebra/Linear.lean#L43) · [`Noise.IsIntegral.smul`](../../LevyIntegration/Algebra/Linear.lean#L54) · [`Noise.mem_integrableFields`](../../LevyIntegration/Algebra/Linear.lean#L97) · [`Noise.mem_integrableFields_iff_daniell`](../../LevyIntegration/Algebra/Linear.lean#L100) · [`Noise.isIntegral_value`](../../LevyIntegration/Algebra/Linear.lean#L110) · [`Noise.isIntegral_integralLinear`](../../LevyIntegration/Algebra/Linear.lean#L129) · [`Noise.integralLinear_congr`](../../LevyIntegration/Algebra/Linear.lean#L133)
- **Definitions and types** · [`Noise.integrableFields`](../../LevyIntegration/Algebra/Linear.lean#L85) · [`Noise.value`](../../LevyIntegration/Algebra/Linear.lean#L106) · [`Noise.integralLinear`](../../LevyIntegration/Algebra/Linear.lean#L117)

## [Approximants](../../LevyIntegration/Approximants.lean)

Bounds on retained counts and existence of the ordinary integrals in each approximant.

- **Results** · [`above_count_bound`](../../LevyIntegration/Approximants.lean#L17) · [`Noise.finiteApproximants_of_counts`](../../LevyIntegration/Approximants.lean#L83)
- **Private proofs** · [`retained_compensator_le`](../../LevyIntegration/Approximants.lean#L33) · [`bounded_of_finite_large_count`](../../LevyIntegration/Approximants.lean#L44) · [`retained_sum_integrable`](../../LevyIntegration/Approximants.lean#L67)

## [BasicTheory](../../LevyIntegration/BasicTheory.lean)

Subtraction for arbitrary predictable admissible inputs.

- **Results** · [`Noise.linear`](../../LevyIntegration/BasicTheory.lean#L15)

## [Basis](../../LevyIntegration/Basis.lean)

Evaluation of a simple field by finite sums of basis values. [CK](../../README.md#ref-ck)

- **Results** · [`Noise.simple_value_iff`](../../LevyIntegration/Basis.lean#L28) · [`Noise.basis_sum`](../../LevyIntegration/Basis.lean#L53)
- **Definitions and types** · [`Noise.SimpleValue`](../../LevyIntegration/Basis.lean#L23)

## [Canonical](../../LevyIntegration/Canonical.lean)

Measurable existence and equivalence of the cutoff and localized Lévy–Itô descriptions. [CK](../../README.md#ref-ck)

- **Results** · [`Noise.local_limit`](../../LevyIntegration/Canonical.lean#L41) · [`Noise.integral_exists_measurable`](../../LevyIntegration/Canonical.lean#L50) · [`Noise.integral_exists`](../../LevyIntegration/Canonical.lean#L59) · [`Noise.integral_iff_canonical`](../../LevyIntegration/Canonical.lean#L64)
- **Definitions and types** · [`Noise.Canonical`](../../LevyIntegration/Canonical.lean#L37)
- **Private proofs** · [`restrict_limit`](../../LevyIntegration/Canonical.lean#L19) · [`translate_limit`](../../LevyIntegration/Canonical.lean#L26)

## [CanonicalBase](../../LevyIntegration/CanonicalBase.lean)

Characteristic levels, localized small jumps, measurability and splitting of approximants.

- **Results** · [`Noise.levelEvent_meas`](../../LevyIntegration/CanonicalBase.lean#L25) · [`Noise.levelEvent_cover`](../../LevyIntegration/CanonicalBase.lean#L30) · [`Noise.small_predictable`](../../LevyIntegration/CanonicalBase.lean#L40) · [`Noise.small_finite`](../../LevyIntegration/CanonicalBase.lean#L44) · [`Noise.approx_meas`](../../LevyIntegration/CanonicalBase.lean#L64) · [`Noise.approx_split`](../../LevyIntegration/CanonicalBase.lean#L92)
- **Definitions and types** · [`Noise.mass`](../../LevyIntegration/CanonicalBase.lean#L19) · [`Noise.levelEvent`](../../LevyIntegration/CanonicalBase.lean#L22) · [`Noise.stop`](../../LevyIntegration/CanonicalBase.lean#L34) · [`Noise.small`](../../LevyIntegration/CanonicalBase.lean#L37) · [`Noise.largeDrift`](../../LevyIntegration/CanonicalBase.lean#L61)
- **Private proofs** · [`split_retain`](../../LevyIntegration/CanonicalBase.lean#L76)

## [CapTriangle](../../LevyIntegration/CapTriangle.lean)

Subtraction and partition inequalities for capped squares.

- **Results** · [`cap_sub_le`](../../LevyIntegration/CapTriangle.lean#L15) · [`cap_partition_le`](../../LevyIntegration/CapTriangle.lean#L46)
- **Private proofs** · [`cap_step`](../../LevyIntegration/CapTriangle.lean#L31) · [`cap_two_steps`](../../LevyIntegration/CapTriangle.lean#L37)

## [CellDrift](../../LevyIntegration/CellDrift.lean)

Controlling the drift of a simple field by the mesh of the partition.

- **Results** · [`Noise.SimpleField.drift_mesh`](../../LevyIntegration/CellDrift.lean#L75)
- **Private proofs** · [`Noise.cell_compensation_bound`](../../LevyIntegration/CellDrift.lean#L25) · [`Noise.drift_approx_bound`](../../LevyIntegration/CellDrift.lean#L34) · [`Noise.SimpleField.drift_density_bound`](../../LevyIntegration/CellDrift.lean#L52)

## [CellExistence](../../LevyIntegration/CellExistence.lean)

Existence of sufficiently fine finite partitions.

- **Results** · [`exists_cells`](../../LevyIntegration/CellExistence.lean#L70)
- **Private proofs** · [`small_cover`](../../LevyIntegration/CellExistence.lean#L22)

## [CellPartition](../../LevyIntegration/CellPartition.lean)

A finite measurable partition with disjoint cells and a specified union.

- **Definitions and types** · [`CellPartition`](../../LevyIntegration/CellPartition.lean#L16)

## [CellSimple](../../LevyIntegration/CellSimple.lean)

Restricting simple predictable fields to cells.

- **Results** · [`Noise.Predictable.cell`](../../LevyIntegration/CellSimple.lean#L18) · [`Noise.SimpleField.cell`](../../LevyIntegration/CellSimple.lean#L28)

## [CellSums](../../LevyIntegration/CellSums.lean)

Additivity of measures and integrals over the cells of a partition.

- **Results** · [`CellPartition.iUnion`](../../LevyIntegration/CellSums.lean#L17) · [`CellPartition.sum_lintegral`](../../LevyIntegration/CellSums.lean#L20) · [`CellPartition.sum_integral`](../../LevyIntegration/CellSums.lean#L25) · [`CellPartition.sum_measure`](../../LevyIntegration/CellSums.lean#L30)

## [Centered](../../LevyIntegration/Centered.lean)

Pathwise centering for integrable marked fields and the second moment upper bound as a predicate.

- **Definitions and types** · [`Noise.centered`](../../LevyIntegration/Centered.lean#L19) · [`Noise.Isometry`](../../LevyIntegration/Centered.lean#L23)

## [CenteredMoment](../../LevyIntegration/CenteredMoment.lean)

Measurability, first moment, tails and power estimates for centered integrals. [MR](../../README.md#ref-mr)

- **Results** · [`Noise.centered_aemeasurable`](../../LevyIntegration/CenteredMoment.lean#L36) · [`Noise.centered_first`](../../LevyIntegration/CenteredMoment.lean#L51) · [`Noise.centered_tail`](../../LevyIntegration/CenteredMoment.lean#L159) · [`Noise.centered_moment`](../../LevyIntegration/CenteredMoment.lean#L186)
- **Private proofs** · [`Noise.centered_integrable_ae`](../../LevyIntegration/CenteredMoment.lean#L25) · [`Noise.keep_predictable`](../../LevyIntegration/CenteredMoment.lean#L66) · [`Noise.keep_finite`](../../LevyIntegration/CenteredMoment.lean#L71) · [`Noise.centered_keep_split`](../../LevyIntegration/CenteredMoment.lean#L77) · [`Noise.keep_integral`](../../LevyIntegration/CenteredMoment.lean#L94) · [`Noise.half_tail`](../../LevyIntegration/CenteredMoment.lean#L110) · [`Noise.centered_large_tail`](../../LevyIntegration/CenteredMoment.lean#L123) · [`Noise.centered_small_tail`](../../LevyIntegration/CenteredMoment.lean#L142)
- **Private definitions** · [`Noise.keep`](../../LevyIntegration/CenteredMoment.lean#L63)

## [Characteristic](../../LevyIntegration/Characteristic.lean)

Bounds on the drift correction and pointwise finiteness of the characteristic.

- **Results** · [`abs_iff_enorm`](../../LevyIntegration/Characteristic.lean#L13) · [`drift_correction_le`](../../LevyIntegration/Characteristic.lean#L18) · [`Noise.scaled_two_finite`](../../LevyIntegration/Characteristic.lean#L38) · [`Noise.characteristic_finite`](../../LevyIntegration/Characteristic.lean#L54)

## [CharacteristicDCT](../../LevyIntegration/CharacteristicDCT.lean)

Drift under scaling, domination of the characteristic and dominated convergence. [CK](../../README.md#ref-ck)

- **Results** · [`Noise.drift_scale`](../../LevyIntegration/CharacteristicDCT.lean#L45) · [`Noise.characteristic_scale_le`](../../LevyIntegration/CharacteristicDCT.lean#L60) · [`Noise.characteristic_le_two_mul`](../../LevyIntegration/CharacteristicDCT.lean#L80) · [`Noise.admissible_mono`](../../LevyIntegration/CharacteristicDCT.lean#L90) · [`Noise.tendsto_characteristic_zero`](../../LevyIntegration/CharacteristicDCT.lean#L107) · [`Noise.characteristic_dct`](../../LevyIntegration/CharacteristicDCT.lean#L149)
- **Private proofs** · [`Noise.scaled_sq_le`](../../LevyIntegration/CharacteristicDCT.lean#L24) · [`Noise.scale_correction_le`](../../LevyIntegration/CharacteristicDCT.lean#L31) · [`Noise.cutoff_tendsto_zero`](../../LevyIntegration/CharacteristicDCT.lean#L98)

## [Collision](../../LevyIntegration/Collision.lean)

Probability bounds for multiple retained points in one cell.

- **Results** · [`Noise.collision_probability`](../../LevyIntegration/Collision.lean#L51) · [`Noise.collision_control`](../../LevyIntegration/Collision.lean#L69)
- **Private proofs** · [`Noise.collision_positive`](../../LevyIntegration/Collision.lean#L26)

## [CompensatedL2](../../LevyIntegration/CompensatedL2.lean)

Existence, square convergence and almost sure uniqueness for the compensated integral. [E](../../README.md#ref-e)

- **Results** · [`Noise.centered_difference_le`](../../LevyIntegration/CompensatedL2.lean#L35) · [`Noise.retainedGap_tendsto`](../../LevyIntegration/CompensatedL2.lean#L62) · [`Noise.exists_compensated`](../../LevyIntegration/CompensatedL2.lean#L142) · [`Noise.CompensatedL2.square_limit`](../../LevyIntegration/CompensatedL2.lean#L176) · [`Noise.CompensatedL2.converges`](../../LevyIntegration/CompensatedL2.lean#L191) · [`Noise.CompensatedL2.ae_eq`](../../LevyIntegration/CompensatedL2.lean#L198)
- **Definitions and types** · [`Noise.CompensatedL2`](../../LevyIntegration/CompensatedL2.lean#L27) · [`Noise.retainedGap`](../../LevyIntegration/CompensatedL2.lean#L59)
- **Private proofs** · [`Noise.retain_cauchy`](../../LevyIntegration/CompensatedL2.lean#L89) · [`Noise.retain_compare_le`](../../LevyIntegration/CompensatedL2.lean#L99) · [`Noise.retain_compare`](../../LevyIntegration/CompensatedL2.lean#L112)

## [Compensation](../../LevyIntegration/Compensation.lean)

The compensation identity for nonnegative predictable functions of time, position and mark. [E](../../README.md#ref-e)

- **Results** · [`Noise.Predictable.marked`](../../LevyIntegration/Compensation.lean#L29) · [`Noise.MarkedPredictable.aemeasurable`](../../LevyIntegration/Compensation.lean#L151) · [`Noise.MarkedPredictable.measurable_intensity`](../../LevyIntegration/Compensation.lean#L157) · [`Noise.compensation`](../../LevyIntegration/Compensation.lean#L164)
- **Definitions and types** · [`Noise.MarkedPredictable`](../../LevyIntegration/Compensation.lean#L23)
- **Private proofs** · [`Noise.mark_measurable`](../../LevyIntegration/Compensation.lean#L36) · [`Noise.integral_window`](../../LevyIntegration/Compensation.lean#L47) · [`Noise.marked_window`](../../LevyIntegration/Compensation.lean#L89) · [`Noise.compensate`](../../LevyIntegration/Compensation.lean#L111)

## [Continuity](../../LevyIntegration/Continuity.lean)

Probability bound by the capped characteristic and convergence in probability.

- **Results** · [`Noise.probability_le_capped_characteristic`](../../LevyIntegration/Continuity.lean#L208) · [`Noise.tendsto_of_characteristic`](../../LevyIntegration/Continuity.lean#L232)
- **Private proofs** · [`Noise.charTotal_meas`](../../LevyIntegration/Continuity.lean#L35) · [`Noise.integral_limit_meas`](../../LevyIntegration/Continuity.lean#L38) · [`Noise.charTotal_atUnit_le`](../../LevyIntegration/Continuity.lean#L50) · [`Noise.sampled_path_bound`](../../LevyIntegration/Continuity.lean#L73) · [`Noise.unit_eq`](../../LevyIntegration/Continuity.lean#L81) · [`Noise.real_abs_le_one_iff`](../../LevyIntegration/Continuity.lean#L85) · [`Noise.retainedUnit_square_le`](../../LevyIntegration/Continuity.lean#L88) · [`Noise.unit_agreement`](../../LevyIntegration/Continuity.lean#L96) · [`Noise.unit_localDrift_le`](../../LevyIntegration/Continuity.lean#L154) · [`Noise.sq_difference_le`](../../LevyIntegration/Continuity.lean#L162) · [`Noise.unit_second_moment`](../../LevyIntegration/Continuity.lean#L170)
- **Private definitions** · [`Noise.charTotal`](../../LevyIntegration/Continuity.lean#L26) · [`Noise.atUnit`](../../LevyIntegration/Continuity.lean#L29) · [`Noise.retainedUnit`](../../LevyIntegration/Continuity.lean#L32)

## [Correction](../../LevyIntegration/Correction.lean)

A single integrable difference for the correction term and its cutoff limit.

- **Results** · [`measurable_adjust`](../../LevyIntegration/Correction.lean#L25) · [`abs_adjust_self`](../../LevyIntegration/Correction.lean#L32) · [`tendsto_adjust`](../../LevyIntegration/Correction.lean#L69)
- **Definitions and types** · [`adjust`](../../LevyIntegration/Correction.lean#L21)
- **Private proofs** · [`adjust_bound`](../../LevyIntegration/Correction.lean#L51)

## [CountFinite](../../LevyIntegration/CountFinite.lean)

Finite counts above each positive cutoff from the sampled sum.

- **Results** · [`Noise.counts_of_sampled`](../../LevyIntegration/CountFinite.lean#L18)

## [CutoffError](../../LevyIntegration/CutoffError.lean)

The omitted centered contribution, its limit and bounds for individual cells and sums.

- **Results** · [`measurable_omitted`](../../LevyIntegration/CutoffError.lean#L23) · [`omitted_zero`](../../LevyIntegration/CutoffError.lean#L26) · [`Noise.SimpleField.error_limit`](../../LevyIntegration/CutoffError.lean#L32) · [`Noise.SimpleField.approx_error`](../../LevyIntegration/CutoffError.lean#L62) · [`Noise.SimpleField.sum_error`](../../LevyIntegration/CutoffError.lean#L80) · [`Noise.SimpleField.cell_error`](../../LevyIntegration/CutoffError.lean#L104)
- **Definitions and types** · [`omitted`](../../LevyIntegration/CutoffError.lean#L20) · [`Noise.errorMass`](../../LevyIntegration/CutoffError.lean#L29)

## [Daniell](../../LevyIntegration/Daniell.lean)

Existence on simple fields and sufficiency of the characteristic conditions for extension. [CK](../../README.md#ref-ck)

- **Results** · [`Noise.simple_exists`](../../LevyIntegration/Daniell.lean#L22) · [`Noise.simple_continuity`](../../LevyIntegration/Daniell.lean#L25) · [`Noise.dominated_limit`](../../LevyIntegration/Daniell.lean#L30) · [`Noise.IsIntegral.daniell`](../../LevyIntegration/Daniell.lean#L37) · [`Noise.integral_iff_daniell`](../../LevyIntegration/Daniell.lean#L57) · [`Noise.integral_iff_admissible_daniell`](../../LevyIntegration/Daniell.lean#L64)

## [DaniellCriterion](../../LevyIntegration/DaniellCriterion.lean)

The explicit two-sided criterion, existence and convergence for every valid approximation. [CK](../../README.md#ref-ck)

- **Results** · [`Noise.daniell_criterion`](../../LevyIntegration/DaniellCriterion.lean#L23) · [`Noise.DaniellIntegrable.exists_extension`](../../LevyIntegration/DaniellCriterion.lean#L35) · [`Noise.Extension.tendsto`](../../LevyIntegration/DaniellCriterion.lean#L41)

## [DaniellMean](../../LevyIntegration/DaniellMean.lean)

The simple-test supremum, its bounds and its sequential convergence criterion. [CK](../../README.md#ref-ck)

- **Results** · [`Noise.integral_mean_le`](../../LevyIntegration/DaniellMean.lean#L30) · [`Noise.daniellMean_mono`](../../LevyIntegration/DaniellMean.lean#L36) · [`Noise.daniellMean_le_one`](../../LevyIntegration/DaniellMean.lean#L43) · [`Noise.in_measure_of_mean`](../../LevyIntegration/DaniellMean.lean#L83) · [`Noise.daniell_iff_mean`](../../LevyIntegration/DaniellMean.lean#L115)
- **Definitions and types** · [`Noise.daniellMean`](../../LevyIntegration/DaniellMean.lean#L26)
- **Private proofs** · [`Noise.mean_le_level`](../../LevyIntegration/DaniellMean.lean#L52) · [`Noise.mean_of_in_measure`](../../LevyIntegration/DaniellMean.lean#L69) · [`Noise.select_test`](../../LevyIntegration/DaniellMean.lean#L102)

## [DominatedMean](../../LevyIntegration/DominatedMean.lean)

Dominated simple approximation and control of an integral by the mean of an envelope.

- **Results** · [`Noise.simple_dominated`](../../LevyIntegration/DominatedMean.lean#L65) · [`Noise.integral_dominated_mean`](../../LevyIntegration/DominatedMean.lean#L108)
- **Private proofs** · [`Noise.lower_bounds`](../../LevyIntegration/DominatedMean.lean#L27) · [`Noise.lower_tendsto`](../../LevyIntegration/DominatedMean.lean#L35) · [`Noise.inward_bounds`](../../LevyIntegration/DominatedMean.lean#L42) · [`Noise.inward_tendsto`](../../LevyIntegration/DominatedMean.lean#L58)
- **Private definitions** · [`Noise.lower`](../../LevyIntegration/DominatedMean.lean#L24) · [`Noise.inward`](../../LevyIntegration/DominatedMean.lean#L40)

## [DriftNecessity](../../LevyIntegration/DriftNecessity.lean)

Controlling the probability of a large absolute drift using the Daniell mean.

- **Results** · [`Noise.bad_drift_le_mean`](../../LevyIntegration/DriftNecessity.lean#L266) · [`Noise.bad_drift_le`](../../LevyIntegration/DriftNecessity.lean#L284)
- **Private proofs** · [`Noise.box_mono`](../../LevyIntegration/DriftNecessity.lean#L29) · [`Noise.box_eventually`](../../LevyIntegration/DriftNecessity.lean#L32) · [`Noise.box_meas`](../../LevyIntegration/DriftNecessity.lean#L38) · [`Noise.box_pred`](../../LevyIntegration/DriftNecessity.lean#L43) · [`Noise.box_finite`](../../LevyIntegration/DriftNecessity.lean#L55) · [`Noise.jumpMass_indicator`](../../LevyIntegration/DriftNecessity.lean#L69) · [`Noise.orient_meas`](../../LevyIntegration/DriftNecessity.lean#L80) · [`Noise.drift_negate`](../../LevyIntegration/DriftNecessity.lean#L84) · [`Noise.drift_orient`](../../LevyIntegration/DriftNecessity.lean#L94) · [`Noise.jump_orient`](../../LevyIntegration/DriftNecessity.lean#L100) · [`Noise.char_orient`](../../LevyIntegration/DriftNecessity.lean#L107) · [`Noise.box_drift_eq`](../../LevyIntegration/DriftNecessity.lean#L117) · [`Noise.mass_infinite_boxes`](../../LevyIntegration/DriftNecessity.lean#L145) · [`Noise.box_test_bound`](../../LevyIntegration/DriftNecessity.lean#L165) · [`Noise.outside_le`](../../LevyIntegration/DriftNecessity.lean#L211) · [`Noise.jump_outside_le`](../../LevyIntegration/DriftNecessity.lean#L217) · [`Noise.outside_pred`](../../LevyIntegration/DriftNecessity.lean#L223) · [`Noise.outside_infinite`](../../LevyIntegration/DriftNecessity.lean#L226) · [`Noise.outside_vanish`](../../LevyIntegration/DriftNecessity.lean#L240)
- **Private definitions** · [`Noise.box`](../../LevyIntegration/DriftNecessity.lean#L26) · [`Noise.orient`](../../LevyIntegration/DriftNecessity.lean#L78) · [`Noise.boxDrift`](../../LevyIntegration/DriftNecessity.lean#L114) · [`Noise.outside`](../../LevyIntegration/DriftNecessity.lean#L208)

## [DriftNoise](../../LevyIntegration/DriftNoise.lean)

A tail estimate for the jump contribution independent of the drift.

- **Results** · [`Noise.jumpMass_meas`](../../LevyIntegration/DriftNoise.lean#L29) · [`Noise.scaled_sq_at_zero`](../../LevyIntegration/DriftNoise.lean#L39) · [`Noise.drift_tail`](../../LevyIntegration/DriftNoise.lean#L164)
- **Definitions and types** · [`Noise.jumpMass`](../../LevyIntegration/DriftNoise.lean#L26)
- **Private proofs** · [`Noise.jumpMass_atUnit_le`](../../LevyIntegration/DriftNoise.lean#L42) · [`Noise.sampled_path`](../../LevyIntegration/DriftNoise.lean#L69) · [`Noise.unit_eq`](../../LevyIntegration/DriftNoise.lean#L77) · [`Noise.real_abs_le_one_iff`](../../LevyIntegration/DriftNoise.lean#L84) · [`Noise.retainedUnit_square_le`](../../LevyIntegration/DriftNoise.lean#L87) · [`Noise.unit_agreement`](../../LevyIntegration/DriftNoise.lean#L95) · [`Noise.unit_localDrift`](../../LevyIntegration/DriftNoise.lean#L154)
- **Private definitions** · [`Noise.atUnit`](../../LevyIntegration/DriftNoise.lean#L33) · [`Noise.retainedUnit`](../../LevyIntegration/DriftNoise.lean#L36)

## [EventIsometry](../../LevyIntegration/EventIsometry.lean)

Mixed moments and isometry for compensated indicator integrals. [E](../../README.md#ref-e)

- **Results** · [`Noise.setIntegral_centeredCount_mul_future`](../../LevyIntegration/EventIsometry.lean#L263) · [`Noise.compensatedEvent_prod`](../../LevyIntegration/EventIsometry.lean#L298) · [`Noise.memLp_compensatedEvent`](../../LevyIntegration/EventIsometry.lean#L338) · [`Noise.event_isometry`](../../LevyIntegration/EventIsometry.lean#L346)
- **Definitions and types** · [`Noise.compensatedEvent`](../../LevyIntegration/EventIsometry.lean#L30)
- **Private proofs** · [`Noise.event_pi`](../../LevyIntegration/EventIsometry.lean#L40) · [`Noise.univ_event`](../../LevyIntegration/EventIsometry.lean#L48) · [`Noise.hasSum_real_disjoint`](../../LevyIntegration/EventIsometry.lean#L53) · [`Noise.hasSum_real_sections`](../../LevyIntegration/EventIsometry.lean#L65) · [`Noise.abs_compensatedEvent_le`](../../LevyIntegration/EventIsometry.lean#L75) · [`Noise.eventBound_le`](../../LevyIntegration/EventIsometry.lean#L81) · [`Noise.memLp_events`](../../LevyIntegration/EventIsometry.lean#L92) · [`Noise.compensatedEvent_compl`](../../LevyIntegration/EventIsometry.lean#L116) · [`Noise.hasSum_event_integrals`](../../LevyIntegration/EventIsometry.lean#L131) · [`Noise.covEq_swap`](../../LevyIntegration/EventIsometry.lean#L167) · [`Noise.covEq_extend`](../../LevyIntegration/EventIsometry.lean#L172) · [`Noise.covEq_of_rectangles`](../../LevyIntegration/EventIsometry.lean#L216) · [`Noise.past_future_zero`](../../LevyIntegration/EventIsometry.lean#L230) · [`Noise.covEq_ordered`](../../LevyIntegration/EventIsometry.lean#L309) · [`Noise.memLp_window_count`](../../LevyIntegration/EventIsometry.lean#L329)
- **Private definitions** · [`Noise.eventBound`](../../LevyIntegration/EventIsometry.lean#L35) · [`Noise.covEq`](../../LevyIntegration/EventIsometry.lean#L162)

## [Extension](../../LevyIntegration/Extension.lean)

Outer mean, agreement on predictable fields, existence and uniqueness of the extension. [CK](../../README.md#ref-ck)

- **Results** · [`Noise.outerMean_eq`](../../LevyIntegration/Extension.lean#L39) · [`Noise.extension_iff_daniell`](../../LevyIntegration/Extension.lean#L52) · [`Noise.Extension.unique`](../../LevyIntegration/Extension.lean#L64) · [`Noise.integral_iff_extension`](../../LevyIntegration/Extension.lean#L70) · [`Noise.extension_exists`](../../LevyIntegration/Extension.lean#L74)
- **Definitions and types** · [`Noise.simpleMean`](../../LevyIntegration/Extension.lean#L24) · [`Noise.outerMean`](../../LevyIntegration/Extension.lean#L29) · [`Noise.Extension`](../../LevyIntegration/Extension.lean#L34)

## [IndicatorBasis](../../LevyIntegration/IndicatorBasis.lean)

Basis values on predictable sets and their identification with indicator integrals. [CK](../../README.md#ref-ck)

- **Results** · [`Noise.SimpleField.level_indicator`](../../LevyIntegration/IndicatorBasis.lean#L27) · [`Noise.SimpleField.exists_full_level`](../../LevyIntegration/IndicatorBasis.lean#L41) · [`Noise.SimpleField.integral_iff_compensated`](../../LevyIntegration/IndicatorBasis.lean#L63) · [`Noise.basis_iff_integral`](../../LevyIntegration/IndicatorBasis.lean#L87)
- **Definitions and types** · [`Noise.BasisValue`](../../LevyIntegration/IndicatorBasis.lean#L80)

## [Integrable](../../LevyIntegration/Integrable.lean)

Composition and subtraction of predictable fields, and finiteness of all admissible approximants.

- **Results** · [`Noise.Predictable.sub`](../../LevyIntegration/Integrable.lean#L21) · [`Noise.Predictable.comp`](../../LevyIntegration/Integrable.lean#L25) · [`Noise.Predictable.finite`](../../LevyIntegration/Integrable.lean#L29)

## [Integral](../../LevyIntegration/Integral.lean)

Truncation, transformed drift, admissibility, cutoff limits and agreement of representatives. [CK](../../README.md#ref-ck)

- **Results** · [`Noise.IsIntegral.congr`](../../LevyIntegration/Integral.lean#L51)
- **Definitions and types** · [`χ`](../../LevyIntegration/Integral.lean#L21) · [`Noise.drift`](../../LevyIntegration/Integral.lean#L23) · [`Noise.characteristic`](../../LevyIntegration/Integral.lean#L26) · [`Noise.admissible`](../../LevyIntegration/Integral.lean#L29) · [`above`](../../LevyIntegration/Integral.lean#L32) · [`Noise.approx`](../../LevyIntegration/Integral.lean#L35) · [`Noise.finiteApproximants`](../../LevyIntegration/Integral.lean#L41) · [`Noise.IsIntegral`](../../LevyIntegration/Integral.lean#L46)

## [Isometry](../../LevyIntegration/Isometry.lean)

Extension of the upper bound to predictable inputs of finite expected absolute integral. [E](../../README.md#ref-e)

- **Results** · [`Noise.isometry`](../../LevyIntegration/Isometry.lean#L148)
- **Private proofs** · [`Noise.simple_approximation`](../../LevyIntegration/Isometry.lean#L24) · [`Noise.measurable_lift`](../../LevyIntegration/Isometry.lean#L65) · [`Noise.approximation`](../../LevyIntegration/Isometry.lean#L79) · [`Noise.region_measurable`](../../LevyIntegration/Isometry.lean#L93) · [`Noise.region_finite`](../../LevyIntegration/Isometry.lean#L97) · [`Noise.integrated_approximation`](../../LevyIntegration/Isometry.lean#L101) · [`Noise.fatou_sq`](../../LevyIntegration/Isometry.lean#L132)
- **Private definitions** · [`Noise.region`](../../LevyIntegration/Isometry.lean#L90)

## [JumpMean](../../LevyIntegration/JumpMean.lean)

The bound with constant 400 for simple and then arbitrary predictable fields.

- **Results** · [`Noise.SimpleField.retained_mean`](../../LevyIntegration/JumpMean.lean#L29) · [`Noise.SimpleField.sample_mean`](../../LevyIntegration/JumpMean.lean#L89) · [`Noise.sample_mean`](../../LevyIntegration/JumpMean.lean#L104)
- **Private proofs** · [`retain_le_of_le`](../../LevyIntegration/JumpMean.lean#L78)

## [JumpTimes](../../LevyIntegration/JumpTimes.lean)

Simplicity in time, sample measures and summation over jumps.

- **Results** · [`measurable_markTime`](../../LevyIntegration/JumpTimes.lean#L28) · [`Noise.intensity_time_null`](../../LevyIntegration/JumpTimes.lean#L41) · [`Noise.ae_simpleSample`](../../LevyIntegration/JumpTimes.lean#L126) · [`SimpleSample.sliceValue_at`](../../LevyIntegration/JumpTimes.lean#L187) · [`SimpleSample.slice_null`](../../LevyIntegration/JumpTimes.lean#L191) · [`SimpleSample.hasSum_slices`](../../LevyIntegration/JumpTimes.lean#L199) · [`SimpleSample.slice_transform`](../../LevyIntegration/JumpTimes.lean#L228) · [`pathJump_eq`](../../LevyIntegration/JumpTimes.lean#L236)
- **Definitions and types** · [`pathJump`](../../LevyIntegration/JumpTimes.lean#L23) · [`markTime`](../../LevyIntegration/JumpTimes.lean#L26) · [`SimpleSample`](../../LevyIntegration/JumpTimes.lean#L31) · [`sliceValue`](../../LevyIntegration/JumpTimes.lean#L179)
- **Private proofs** · [`Noise.window_simple`](../../LevyIntegration/JumpTimes.lean#L50) · [`Noise.ae_finite_windows`](../../LevyIntegration/JumpTimes.lean#L110)

## [LargeMarks](../../LevyIntegration/LargeMarks.lean)

Integer counts, the minimum positive mass of a set and pathwise bounds on large marks.

- **Results** · [`Noise.ae_nat_count`](../../LevyIntegration/LargeMarks.lean#L26) · [`Noise.ae_window_null_of_lt_one`](../../LevyIntegration/LargeMarks.lean#L72) · [`Noise.ae_null_of_lt_one`](../../LevyIntegration/LargeMarks.lean#L94) · [`Noise.ae_eventually_no_large_marks`](../../LevyIntegration/LargeMarks.lean#L120)
- **Private proofs** · [`Noise.null_of_lt_one_on_basis`](../../LevyIntegration/LargeMarks.lean#L52)

## [Law.CountLaw](../../LevyIntegration/Law/CountLaw.lean)

Characteristic functions of Poisson counts and joint laws for finite disjoint families. [E](../../README.md#ref-e)

- **Results** · [`phase_zero`](../../LevyIntegration/Law/CountLaw.lean#L26) · [`norm_phase`](../../LevyIntegration/Law/CountLaw.lean#L28) · [`phase_continuous`](../../LevyIntegration/Law/CountLaw.lean#L31) · [`phase_add`](../../LevyIntegration/Law/CountLaw.lean#L33) · [`phase_sub`](../../LevyIntegration/Law/CountLaw.lean#L36) · [`phase_sum`](../../LevyIntegration/Law/CountLaw.lean#L41) · [`phase_poisson`](../../LevyIntegration/Law/CountLaw.lean#L45) · [`Noise.counts_measurable`](../../LevyIntegration/Law/CountLaw.lean#L61) · [`Noise.counts_law`](../../LevyIntegration/Law/CountLaw.lean#L65) · [`Noise.phase_counts`](../../LevyIntegration/Law/CountLaw.lean#L90)
- **Definitions and types** · [`phase`](../../LevyIntegration/Law/CountLaw.lean#L24) · [`Noise.counts`](../../LevyIntegration/Law/CountLaw.lean#L57)

## [Law.Deterministic](../../LevyIntegration/Law/Deterministic.lean)

The characteristic function of a deterministic admissible integrand. [RR](../../README.md#ref-rr)

- **Results** · [`Noise.IsIntegral.phase_deterministic`](../../LevyIntegration/Law/Deterministic.lean#L89)
- **Private proofs** · [`Noise.phase_window'`](../../LevyIntegration/Law/Deterministic.lean#L28) · [`Noise.phase_centered_window`](../../LevyIntegration/Law/Deterministic.lean#L53)

## [Law.Exponent](../../LevyIntegration/Law/Exponent.lean)

The Lévy–Khintchine exponent for finite-volume basis values. [RR](../../README.md#ref-rr) [E](../../README.md#ref-e)

- **Results** · [`Noise.exponent_integrable`](../../LevyIntegration/Law/Exponent.lean#L26) · [`Noise.BasisValue.levy_khintchine`](../../LevyIntegration/Law/Exponent.lean#L30) · [`Noise.BasisValue.charFun`](../../LevyIntegration/Law/Exponent.lean#L58)
- **Definitions and types** · [`Noise.exponent`](../../LevyIntegration/Law/Exponent.lean#L23)

## [Law.Independence](../../LevyIntegration/Law/Independence.lean)

Factorization and independence for deterministic functions with disjoint supports and for disjoint sets. [RR](../../README.md#ref-rr)

- **Results** · [`Noise.IsIntegral.phase_sum_of_disjoint`](../../LevyIntegration/Law/Independence.lean#L38) · [`Noise.IsIntegral.iIndepFun`](../../LevyIntegration/Law/Independence.lean#L99) · [`Noise.BasisValue.iIndepFun`](../../LevyIntegration/Law/Independence.lean#L109)
- **Private proofs** · [`Noise.map_disjoint_sum`](../../LevyIntegration/Law/Independence.lean#L25) · [`Noise.independent_finite`](../../LevyIntegration/Law/Independence.lean#L70)

## [Law.JumpExponent](../../LevyIntegration/Law/JumpExponent.lean)

Bounds and integrability of the compensated complex exponential, then removal of the cutoff.

- **Results** · [`jumpTerm_zero`](../../LevyIntegration/Law/JumpExponent.lean#L24) · [`measurable_jumpTerm`](../../LevyIntegration/Law/JumpExponent.lean#L26) · [`norm_jumpTerm_le`](../../LevyIntegration/Law/JumpExponent.lean#L30) · [`jumpTerm_integrable`](../../LevyIntegration/Law/JumpExponent.lean#L55) · [`activeMarks_measurable`](../../LevyIntegration/Law/JumpExponent.lean#L74) · [`activeMarks_finite`](../../LevyIntegration/Law/JumpExponent.lean#L77) · [`jumpTerm_limit`](../../LevyIntegration/Law/JumpExponent.lean#L87)
- **Definitions and types** · [`jumpTerm`](../../LevyIntegration/Law/JumpExponent.lean#L22) · [`activeMarks`](../../LevyIntegration/Law/JumpExponent.lean#L71)

## [Law.Window](../../LevyIntegration/Law/Window.lean)

Characteristic functions on a finite-intensity window by simple approximation. [E](../../README.md#ref-e)

- **Results** · [`phase_limit`](../../LevyIntegration/Law/Window.lean#L45) · [`Noise.phase_simple_window`](../../LevyIntegration/Law/Window.lean#L59) · [`Noise.simple_window_measurable`](../../LevyIntegration/Law/Window.lean#L78) · [`Noise.phase_window`](../../LevyIntegration/Law/Window.lean#L91)
- **Private proofs** · [`finite_window_sum`](../../LevyIntegration/Law/Window.lean#L24) · [`finite_window_phase`](../../LevyIntegration/Law/Window.lean#L33)

## [LayerMoment](../../LevyIntegration/LayerMoment.lean)

Integration of two tail estimates to bound intermediate moments for 1 < p < 2.

- **Results** · [`layer_moment`](../../LevyIntegration/LayerMoment.lean#L166)
- **Private proofs** · [`largeLayer_integral`](../../LevyIntegration/LayerMoment.lean#L32) · [`smallLayer_integral`](../../LevyIntegration/LayerMoment.lean#L61) · [`largeLayer_measurable`](../../LevyIntegration/LayerMoment.lean#L94) · [`smallLayer_measurable`](../../LevyIntegration/LayerMoment.lean#L101) · [`layer_swap`](../../LevyIntegration/LayerMoment.lean#L108) · [`layer_at_threshold`](../../LevyIntegration/LayerMoment.lean#L127)
- **Private definitions** · [`largeLayer`](../../LevyIntegration/LayerMoment.lean#L26) · [`smallLayer`](../../LevyIntegration/LayerMoment.lean#L29)

## [LevelPredictable](../../LevyIntegration/LevelPredictable.lean)

Predictability of the accumulated characteristic and of restrictions before or through a level.

- **Results** · [`past_eq_iSup`](../../LevyIntegration/LevelPredictable.lean#L30) · [`measurable_throughLevel`](../../LevyIntegration/LevelPredictable.lean#L59) · [`past_eq_iInf`](../../LevyIntegration/LevelPredictable.lean#L70) · [`throughLevel_iff_beforeLevel`](../../LevyIntegration/LevelPredictable.lean#L109) · [`Noise.Predictable.measurable_past`](../../LevyIntegration/LevelPredictable.lean#L118) · [`Noise.Predictable.accumulated`](../../LevyIntegration/LevelPredictable.lean#L152) · [`Noise.Predictable.beforeLevel_set`](../../LevyIntegration/LevelPredictable.lean#L199) · [`Noise.Predictable.throughLevel`](../../LevyIntegration/LevelPredictable.lean#L229) · [`Noise.Predictable.beforeLevel`](../../LevyIntegration/LevelPredictable.lean#L237)
- **Definitions and types** · [`throughLevel`](../../LevyIntegration/LevelPredictable.lean#L26)
- **Private proofs** · [`lifted_null_predictable`](../../LevyIntegration/LevelPredictable.lean#L182)

## [Linear](../../LevyIntegration/Linear.lean)

Representation of the subtraction error by a centered integral and convergence of the error.

- **Results** · [`Noise.approx_sub_eq_centered`](../../LevyIntegration/Linear.lean#L138) · [`Noise.approx_sub_tendsto`](../../LevyIntegration/Linear.lean#L255)
- **Definitions and types** · [`subError`](../../LevyIntegration/Linear.lean#L92)
- **Private proofs** · [`above_remainder`](../../LevyIntegration/Linear.lean#L26) · [`discrepancy_eq`](../../LevyIntegration/Linear.lean#L33) · [`discrepancy_abs`](../../LevyIntegration/Linear.lean#L39) · [`discrepancy_square`](../../LevyIntegration/Linear.lean#L48) · [`discrepancy_first`](../../LevyIntegration/Linear.lean#L64) · [`subError_eq`](../../LevyIntegration/Linear.lean#L96) · [`subError_pred`](../../LevyIntegration/Linear.lean#L100) · [`sampled_meas`](../../LevyIntegration/Linear.lean#L105) · [`sampled_path_le`](../../LevyIntegration/Linear.lean#L109) · [`correctionSub_integrable`](../../LevyIntegration/Linear.lean#L119) · [`truncatedSum_finite`](../../LevyIntegration/Linear.lean#L179) · [`subError_tendsto`](../../LevyIntegration/Linear.lean#L201)
- **Private definitions** · [`discrepancy`](../../LevyIntegration/Linear.lean#L21) · [`truncatedSum`](../../LevyIntegration/Linear.lean#L23) · [`correctionSub`](../../LevyIntegration/Linear.lean#L116)

## [Linearity](../../LevyIntegration/Linearity.lean)

Localization of the subtraction argument by stopping both characteristics.

- **Results** · [`tendstoInMeasure_sub_real`](../../LevyIntegration/Linearity.lean#L26) · [`tendstoInMeasure_of_finite_mass`](../../LevyIntegration/Linearity.lean#L43) · [`Noise.finite_stopped_characteristic`](../../LevyIntegration/Linearity.lean#L80) · [`Noise.stopped_eq_of_mass_lt`](../../LevyIntegration/Linearity.lean#L100) · [`Noise.approx_eq_of_path_eq`](../../LevyIntegration/Linearity.lean#L108) · [`Noise.linear_of_isometry`](../../LevyIntegration/Linearity.lean#L114)

## [LocalMoment](../../LevyIntegration/LocalMoment.lean)

Agreement on an event, limiting drift and the localized estimate for 0 < p ≤ 2.

- **Results** · [`Noise.retained_identity`](../../LevyIntegration/LocalMoment.lean#L20) · [`Noise.localDrift_eq`](../../LevyIntegration/LocalMoment.lean#L43) · [`Noise.retained_limit`](../../LevyIntegration/LocalMoment.lean#L54) · [`Noise.local_moment`](../../LevyIntegration/LocalMoment.lean#L79)

## [Majorants](../../LevyIntegration/Majorants.lean)

Representation of the absolute value of a predictable field as a supremum from below.

- **Results** · [`Noise.abs_fromBelow`](../../LevyIntegration/Majorants.lean#L31)
- **Definitions and types** · [`Noise.FromBelow`](../../LevyIntegration/Majorants.lean#L25)

## [MeanSquare](../../LevyIntegration/MeanSquare.lean)

Construction of a mean-square limit and passage to convergence in probability.

- **Results** · [`exists_square_limit`](../../LevyIntegration/MeanSquare.lean#L44) · [`measure_of_square_limit`](../../LevyIntegration/MeanSquare.lean#L76)
- **Private proofs** · [`eLpNorm_two_formula`](../../LevyIntegration/MeanSquare.lean#L22) · [`square_eLpNorm_two`](../../LevyIntegration/MeanSquare.lean#L27) · [`eLpNorm_two_tendsto`](../../LevyIntegration/MeanSquare.lean#L32)

## [Moments](../../LevyIntegration/Moments.lean)

Rescaling a capped moment of nonnegative order at a nonzero multiplier.

- **Results** · [`scaledMoment_eq`](../../LevyIntegration/Moments.lean#L29)
- **Definitions and types** · [`jumpMoment`](../../LevyIntegration/Moments.lean#L21) · [`scaledMoment`](../../LevyIntegration/Moments.lean#L25)

## [Necessity](../../LevyIntegration/Necessity.lean)

Necessity of both conditions and equivalence of the three representations. [CK](../../README.md#ref-ck)

- **Results** · [`Noise.obs_meas`](../../LevyIntegration/Necessity.lean#L25) · [`Noise.obs_sub_finite`](../../LevyIntegration/Necessity.lean#L30) · [`Noise.SimpleField.obs_finite`](../../LevyIntegration/Necessity.lean#L42) · [`Noise.obs_infinite_le_mean`](../../LevyIntegration/Necessity.lean#L46) · [`Noise.mass_sub_finite`](../../LevyIntegration/Necessity.lean#L64) · [`Noise.mass_infinite_le_mean`](../../LevyIntegration/Necessity.lean#L79) · [`Noise.DaniellIntegrable.admissible`](../../LevyIntegration/Necessity.lean#L105) · [`Noise.Extension.integrable`](../../LevyIntegration/Necessity.lean#L119) · [`Noise.Extension.admissible`](../../LevyIntegration/Necessity.lean#L124) · [`Noise.daniell_integrable_iff`](../../LevyIntegration/Necessity.lean#L128) · [`Noise.extension_iff_integral`](../../LevyIntegration/Necessity.lean#L134) · [`Noise.extension_iff_canonical`](../../LevyIntegration/Necessity.lean#L139)
- **Definitions and types** · [`Noise.obs`](../../LevyIntegration/Necessity.lean#L22) · [`Noise.DaniellIntegrable`](../../LevyIntegration/Necessity.lean#L98)

## [Noise](../../LevyIntegration/Noise.lean)

Noise data, conditional count law, null sets and the first moment on a future set. [E](../../README.md#ref-e)

- **Results** · [`Noise.count_law`](../../LevyIntegration/Noise.lean#L83) · [`Noise.zero_count`](../../LevyIntegration/Noise.lean#L93) · [`Noise.mean_count`](../../LevyIntegration/Noise.lean#L123)
- **Definitions and types** · [`Space`](../../LevyIntegration/Noise.lean#L23) · [`ST`](../../LevyIntegration/Noise.lean#L24) · [`Field`](../../LevyIntegration/Noise.lean#L25) · [`base`](../../LevyIntegration/Noise.lean#L28) · [`Noise`](../../LevyIntegration/Noise.lean#L38) · [`Noise.intensity`](../../LevyIntegration/Noise.lean#L67) · [`Noise.Predictable`](../../LevyIntegration/Noise.lean#L77)
- **Instances** · [`instSigmaFiniteSTBase`](../../LevyIntegration/Noise.lean#L31) · [`Noise.instSigmaFiniteProdSTRealIntensity`](../../LevyIntegration/Noise.lean#L69)
- **Private proofs** · [`Noise.poisson_mass`](../../LevyIntegration/Noise.lean#L102) · [`Noise.poisson_shift`](../../LevyIntegration/Noise.lean#L105) · [`Noise.poisson_mean`](../../LevyIntegration/Noise.lean#L116)

## [NullTransfer](../../LevyIntegration/NullTransfer.lean)

Predictable rectangles and transfer of almost-everywhere equality to the sampled points.

- **Results** · [`Noise.rectangles_inter`](../../LevyIntegration/NullTransfer.lean#L28) · [`Noise.rectangles_le`](../../LevyIntegration/NullTransfer.lean#L36) · [`Noise.time_measurable`](../../LevyIntegration/NullTransfer.lean#L42) · [`Noise.spatial_measurable`](../../LevyIntegration/NullTransfer.lean#L63) · [`Noise.on_window`](../../LevyIntegration/NullTransfer.lean#L86) · [`Noise.null_transfer`](../../LevyIntegration/NullTransfer.lean#L194)
- **Definitions and types** · [`Noise.rectangles`](../../LevyIntegration/NullTransfer.lean#L24) · [`Noise.countIn`](../../LevyIntegration/NullTransfer.lean#L81)
- **Private proofs** · [`Noise.predictable_measurable`](../../LevyIntegration/NullTransfer.lean#L77) · [`Noise.window_null`](../../LevyIntegration/NullTransfer.lean#L154)
- **Private definitions** · [`Noise.onPoints`](../../LevyIntegration/NullTransfer.lean#L74)

## [OnePerCell](../../LevyIntegration/OnePerCell.lean)

Comparing retained jumps to cell values outside the collision event.

- **Results** · [`Noise.SimpleField.retained_cells`](../../LevyIntegration/OnePerCell.lean#L49)
- **Private proofs** · [`Noise.possible_marks`](../../LevyIntegration/OnePerCell.lean#L27)

## [OnePoint](../../LevyIntegration/OnePoint.lean)

An exact capped-square identity for a cell carrying at most one point.

- **Results** · [`one_point_sq`](../../LevyIntegration/OnePoint.lean#L46)
- **Private proofs** · [`constant_at_unit_mass`](../../LevyIntegration/OnePoint.lean#L20)

## [Patch](../../LevyIntegration/Patch.lean)

Combining compatible limits in probability on a countable cover.

- **Results** · [`patch_limit_given`](../../LevyIntegration/Patch.lean#L46) · [`patch_limit`](../../LevyIntegration/Patch.lean#L88)
- **Private proofs** · [`limit_on_subset`](../../LevyIntegration/Patch.lean#L22) · [`limit_on_union`](../../LevyIntegration/Patch.lean#L29)

## [PoissonCovariance](../../LevyIntegration/PoissonCovariance.lean)

Centered counts and their second and mixed moments on past events. [E](../../README.md#ref-e)

- **Results** · [`Noise.measurable_centeredCount`](../../LevyIntegration/PoissonCovariance.lean#L29) · [`Noise.adapted_centeredCount`](../../LevyIntegration/PoissonCovariance.lean#L33) · [`Noise.second_moment_count`](../../LevyIntegration/PoissonCovariance.lean#L50) · [`Noise.memLp_centeredCount`](../../LevyIntegration/PoissonCovariance.lean#L111) · [`Noise.integrable_centeredCount`](../../LevyIntegration/PoissonCovariance.lean#L117) · [`Noise.integrable_centeredCount_mul`](../../LevyIntegration/PoissonCovariance.lean#L123) · [`Noise.setIntegral_centeredCount`](../../LevyIntegration/PoissonCovariance.lean#L140) · [`Noise.setIntegral_centeredCount_sq`](../../LevyIntegration/PoissonCovariance.lean#L152) · [`Noise.centeredCount_union`](../../LevyIntegration/PoissonCovariance.lean#L180) · [`Noise.setIntegral_centeredCount_mul`](../../LevyIntegration/PoissonCovariance.lean#L214)
- **Definitions and types** · [`Noise.centeredCount`](../../LevyIntegration/PoissonCovariance.lean#L26)
- **Private proofs** · [`Noise.succ_mass`](../../LevyIntegration/PoissonCovariance.lean#L38) · [`Noise.count_finite`](../../LevyIntegration/PoissonCovariance.lean#L91) · [`Noise.memLp_count`](../../LevyIntegration/PoissonCovariance.lean#L98) · [`Noise.setIntegral_count`](../../LevyIntegration/PoissonCovariance.lean#L129) · [`Noise.count_identities`](../../LevyIntegration/PoissonCovariance.lean#L190) · [`Noise.polarize`](../../LevyIntegration/PoissonCovariance.lean#L200)

## [PowerIntegral](../../LevyIntegration/PowerIntegral.lean)

Limit in probability of compensated cutoffs and a moment bound for 1 ≤ p ≤ 2. [MR](../../README.md#ref-mr)

- **Results** · [`Noise.compensated_power`](../../LevyIntegration/PowerIntegral.lean#L91)
- **Private proofs** · [`Noise.small_jump_square`](../../LevyIntegration/PowerIntegral.lean#L25) · [`Noise.above_decompose`](../../LevyIntegration/PowerIntegral.lean#L37) · [`Noise.centered_retain_split`](../../LevyIntegration/PowerIntegral.lean#L47) · [`Noise.centered_retain_limit`](../../LevyIntegration/PowerIntegral.lean#L68)

## [Predictable](../../LevyIntegration/Predictable.lean)

Measurability of time for the predictable σ-algebra.

- **Results** · [`Noise.predictable_time`](../../LevyIntegration/Predictable.lean#L14)

## [Rademacher](../../LevyIntegration/Rademacher.lean)

A finite random-sign estimate for a family of real numbers.

- **Results** · [`random_sign_bound`](../../LevyIntegration/Rademacher.lean#L117)
- **Private proofs** · [`pair_signs`](../../LevyIntegration/Rademacher.lean#L25) · [`sign_moments`](../../LevyIntegration/Rademacher.lean#L51) · [`quartic_minorant`](../../LevyIntegration/Rademacher.lean#L71) · [`real_sign_bound`](../../LevyIntegration/Rademacher.lean#L92)
- **Private definitions** · [`signSum`](../../LevyIntegration/Rademacher.lean#L22)

## [RealMark](../../LevyIntegration/RealMark.lean)

Predictable jump products, their cutoffs, measurability and pathwise integrability.

- **Results** · [`measurable_above`](../../LevyIntegration/RealMark.lean#L17) · [`eventually_above`](../../LevyIntegration/RealMark.lean#L21) · [`above_le`](../../LevyIntegration/RealMark.lean#L28) · [`Noise.RealPredictable.path`](../../LevyIntegration/RealMark.lean#L32) · [`Noise.RealPredictable.test_enn`](../../LevyIntegration/RealMark.lean#L35) · [`Noise.RealPredictable.realtest`](../../LevyIntegration/RealMark.lean#L40) · [`Noise.RealPredictable.difference`](../../LevyIntegration/RealMark.lean#L45) · [`Noise.Predictable.jump`](../../LevyIntegration/RealMark.lean#L52) · [`Noise.RealPredictable.truncate`](../../LevyIntegration/RealMark.lean#L61) · [`Noise.RealPredictable.sample_meas`](../../LevyIntegration/RealMark.lean#L64) · [`Noise.RealPredictable.integrable_sample`](../../LevyIntegration/RealMark.lean#L73) · [`Noise.RealPredictable.finite_path`](../../LevyIntegration/RealMark.lean#L81) · [`Noise.RealPredictable.integrable_path`](../../LevyIntegration/RealMark.lean#L87)
- **Definitions and types** · [`jump`](../../LevyIntegration/RealMark.lean#L50) · [`retain`](../../LevyIntegration/RealMark.lean#L59)

## [Retained](../../LevyIntegration/Retained.lean)

Absolute and power bounds for retained jumps, with centering starting at p = 1.

- **Results** · [`retain_first_le`](../../LevyIntegration/Retained.lean#L17) · [`retain_first_finite`](../../LevyIntegration/Retained.lean#L31) · [`retain_power_le`](../../LevyIntegration/Retained.lean#L47) · [`Noise.retained_moment`](../../LevyIntegration/Retained.lean#L53)
- **Definitions and types** · [`Noise.retainedSum`](../../LevyIntegration/Retained.lean#L44)

## [ReverseCompensation](../../LevyIntegration/ReverseCompensation.lean)

Almost sure finiteness of the jump compensator from finiteness of the observed sum.

- **Results** · [`Noise.intensity_finite_of_sample`](../../LevyIntegration/ReverseCompensation.lean#L277)
- **Private proofs** · [`mass_fills_level`](../../LevyIntegration/ReverseCompensation.lean#L29) · [`Noise.sqclip_pred`](../../LevyIntegration/ReverseCompensation.lean#L61) · [`Noise.sqclip_finite`](../../LevyIntegration/ReverseCompensation.lean#L76) · [`Noise.sqclip_tends`](../../LevyIntegration/ReverseCompensation.lean#L91) · [`Noise.sqclip_grows`](../../LevyIntegration/ReverseCompensation.lean#L101) · [`Noise.sqprobe_pred`](../../LevyIntegration/ReverseCompensation.lean#L125) · [`Noise.sampled_le_one`](../../LevyIntegration/ReverseCompensation.lean#L131) · [`Noise.sqprobe_norm`](../../LevyIntegration/ReverseCompensation.lean#L135) · [`Noise.sqprobe_le`](../../LevyIntegration/ReverseCompensation.lean#L140) · [`Noise.sqprobe_mass`](../../LevyIntegration/ReverseCompensation.lean#L150) · [`Noise.sqprobe_mass_le`](../../LevyIntegration/ReverseCompensation.lean#L171) · [`Noise.sqprobe_fills`](../../LevyIntegration/ReverseCompensation.lean#L176) · [`Noise.sqprobe_first`](../../LevyIntegration/ReverseCompensation.lean#L184) · [`Noise.sqprobe_second`](../../LevyIntegration/ReverseCompensation.lean#L189) · [`Noise.sqprobe_lower`](../../LevyIntegration/ReverseCompensation.lean#L198) · [`Noise.sqprobe_null`](../../LevyIntegration/ReverseCompensation.lean#L232)
- **Private definitions** · [`Noise.sqclip`](../../LevyIntegration/ReverseCompensation.lean#L57) · [`Noise.sqstop`](../../LevyIntegration/ReverseCompensation.lean#L118) · [`Noise.sqprobe`](../../LevyIntegration/ReverseCompensation.lean#L122)

## [Sample](../../LevyIntegration/Sample.lean)

Almost sure finiteness of the sampled capped squares under localization.

- **Results** · [`stopped_mass_all`](../../LevyIntegration/Sample.lean#L22) · [`Noise.sampled_finite_of_bound`](../../LevyIntegration/Sample.lean#L42) · [`Noise.characteristic_zero`](../../LevyIntegration/Sample.lean#L64) · [`Noise.sampled_finite_of_stop`](../../LevyIntegration/Sample.lean#L71)
- **Definitions and types** · [`sampled`](../../LevyIntegration/Sample.lean#L37)

## [SampleFatou](../../LevyIntegration/SampleFatou.lean)

Lower semicontinuity of sampled and retained sums in the approximation argument.

- **Results** · [`Noise.sample_fatou`](../../LevyIntegration/SampleFatou.lean#L46) · [`Noise.retained_fatou`](../../LevyIntegration/SampleFatou.lean#L59)
- **Private proofs** · [`Noise.marked_fatou`](../../LevyIntegration/SampleFatou.lean#L23)

## [Scalar](../../LevyIntegration/Scalar.lean)

Real marked predictability and the hypotheses for subtraction and event-local moment bounds.

- **Definitions and types** · [`Mark`](../../LevyIntegration/Scalar.lean#L21) · [`MarkField`](../../LevyIntegration/Scalar.lean#L22) · [`Noise.RealPredictable`](../../LevyIntegration/Scalar.lean#L24) · [`Noise.Linear`](../../LevyIntegration/Scalar.lean#L30) · [`Noise.correction`](../../LevyIntegration/Scalar.lean#L35) · [`Noise.localDrift`](../../LevyIntegration/Scalar.lean#L39) · [`Noise.Agrees`](../../LevyIntegration/Scalar.lean#L45) · [`Noise.LocalMoment`](../../LevyIntegration/Scalar.lean#L50)

## [SignMean](../../LevyIntegration/SignMean.lean)

Bounding the cell integrals by the Daniell mean via sign averaging.

- **Results** · [`Noise.cell_mean_le`](../../LevyIntegration/SignMean.lean#L71)
- **Private proofs** · [`Noise.signed_field_dom`](../../LevyIntegration/SignMean.lean#L28) · [`Noise.signed_mean`](../../LevyIntegration/SignMean.lean#L49)

## [SimpleFields](../../LevyIntegration/SimpleFields.lean)

Simple approximation, closure under differences and uniqueness of a Daniell limit. [CK](../../README.md#ref-ck)

- **Results** · [`Noise.SimpleField.sub`](../../LevyIntegration/SimpleFields.lean#L30) · [`Noise.SimpleField.admissible`](../../LevyIntegration/SimpleFields.lean#L43) · [`Noise.simple_approximation`](../../LevyIntegration/SimpleFields.lean#L70) · [`Noise.Daniell.unique`](../../LevyIntegration/SimpleFields.lean#L181)
- **Definitions and types** · [`Noise.SimpleField`](../../LevyIntegration/SimpleFields.lean#L25) · [`Noise.Daniell`](../../LevyIntegration/SimpleFields.lean#L116)
- **Private proofs** · [`Noise.predictable_restrict`](../../LevyIntegration/SimpleFields.lean#L58) · [`Noise.split_half`](../../LevyIntegration/SimpleFields.lean#L125)

## [SimpleIsometry](../../LevyIntegration/SimpleIsometry.lean)

Exact second moment and the corresponding bound for simple inputs. [E](../../README.md#ref-e)

- **Results** · [`Noise.simple_isometry_eq`](../../LevyIntegration/SimpleIsometry.lean#L101) · [`Noise.simple_isometry`](../../LevyIntegration/SimpleIsometry.lean#L142)
- **Private proofs** · [`Noise.integral_finite_range`](../../LevyIntegration/SimpleIsometry.lean#L21) · [`Noise.lintegral_sq_real`](../../LevyIntegration/SimpleIsometry.lean#L44) · [`Noise.diagonal_sum`](../../LevyIntegration/SimpleIsometry.lean#L56) · [`Noise.simple_data`](../../LevyIntegration/SimpleIsometry.lean#L96)

## [SimpleLinear](../../LevyIntegration/SimpleLinear.lean)

Real linearity on simple fields, indicator sums and decomposition into level sets.

- **Results** · [`Noise.Predictable.smul`](../../LevyIntegration/SimpleLinear.lean#L26) · [`Noise.Predictable.add`](../../LevyIntegration/SimpleLinear.lean#L29) · [`Noise.SimpleField.smul`](../../LevyIntegration/SimpleLinear.lean#L33) · [`Noise.simpleField_zero`](../../LevyIntegration/SimpleLinear.lean#L42) · [`Noise.SimpleField.add`](../../LevyIntegration/SimpleLinear.lean#L46) · [`Noise.isIntegral_zero`](../../LevyIntegration/SimpleLinear.lean#L50) · [`Noise.IsIntegral.add`](../../LevyIntegration/SimpleLinear.lean#L60) · [`Noise.IsIntegral.int_smul`](../../LevyIntegration/SimpleLinear.lean#L66) · [`Noise.SimpleField.isIntegral_rat_smul`](../../LevyIntegration/SimpleLinear.lean#L88) · [`Noise.SimpleField.isIntegral_smul`](../../LevyIntegration/SimpleLinear.lean#L120) · [`Noise.simpleField_finsetSum`](../../LevyIntegration/SimpleLinear.lean#L147) · [`Noise.isIntegral_finsetSum`](../../LevyIntegration/SimpleLinear.lean#L157) · [`Noise.isIntegral_weighted_sum`](../../LevyIntegration/SimpleLinear.lean#L172) · [`Noise.isIntegral_indicator_sum`](../../LevyIntegration/SimpleLinear.lean#L182) · [`Noise.SimpleField.indicator_fiber`](../../LevyIntegration/SimpleLinear.lean#L194) · [`Noise.SimpleField.sum_fibers`](../../LevyIntegration/SimpleLinear.lean#L209) · [`Noise.SimpleField.isIntegral_fibers`](../../LevyIntegration/SimpleLinear.lean#L228)
- **Definitions and types** · [`Noise.SimpleExistence`](../../LevyIntegration/SimpleLinear.lean#L78) · [`Noise.SimpleContinuityInput`](../../LevyIntegration/SimpleLinear.lean#L82) · [`Noise.SimpleField.nonzeroValues`](../../LevyIntegration/SimpleLinear.lean#L191)
- **Private proofs** · [`Noise.rational_scalars`](../../LevyIntegration/SimpleLinear.lean#L103)

## [SmallPower](../../LevyIntegration/SmallPower.lean)

Absolute summability and the raw Poisson moment bound for 0 < p ≤ 1. [CDH](../../README.md#ref-cdh)

- **Results** · [`ae_le_lintegral_of_null_of_lt_one`](../../LevyIntegration/SmallPower.lean#L26) · [`lintegral_eNorm_le_of_null_of_lt_one`](../../LevyIntegration/SmallPower.lean#L45) · [`integrable_of_rpow_of_null_of_lt_one`](../../LevyIntegration/SmallPower.lean#L63) · [`eNorm_integral_rpow_le_of_null_of_lt_one`](../../LevyIntegration/SmallPower.lean#L72) · [`Noise.poisson_moment_le`](../../LevyIntegration/SmallPower.lean#L87) · [`Noise.poisson_integrable_ae`](../../LevyIntegration/SmallPower.lean#L99)

## [SquareClock](../../LevyIntegration/SquareClock.lean)

Predictable stopping and control of the accumulated squared jump contribution.

- **Results** · [`Noise.Predictable.throughSquare`](../../LevyIntegration/SquareClock.lean#L84) · [`stopped_square_mass`](../../LevyIntegration/SquareClock.lean#L93)
- **Private proofs** · [`sq_measurable_past`](../../LevyIntegration/SquareClock.lean#L18) · [`sq_accumulated`](../../LevyIntegration/SquareClock.lean#L53)

## [Stopping](../../LevyIntegration/Stopping.lean)

Accumulated characteristic before a time, its level sets, stopped mass and exhaustion.

- **Results** · [`measurable_past`](../../LevyIntegration/Stopping.lean#L24) · [`measurable_beforeLevel`](../../LevyIntegration/Stopping.lean#L32) · [`stopped_mass`](../../LevyIntegration/Stopping.lean#L42) · [`cover_beforeLevel`](../../LevyIntegration/Stopping.lean#L64)
- **Definitions and types** · [`past`](../../LevyIntegration/Stopping.lean#L21) · [`beforeLevel`](../../LevyIntegration/Stopping.lean#L29)

## [TimeWindow](../../LevyIntegration/TimeWindow.lean)

Product measure on an open positive time window.

- **Results** · [`window_eq`](../../LevyIntegration/TimeWindow.lean#L22)
- **Definitions and types** · [`window`](../../LevyIntegration/TimeWindow.lean#L15)
- **Instances** · [`instSigmaFiniteSTWindow`](../../LevyIntegration/TimeWindow.lean#L18)

## [WindowMean](../../LevyIntegration/WindowMean.lean)

Invariance of the means, integrability and integral under a fixed finite-window exhaustion. [CK](../../README.md#ref-ck)

- **Results** · [`Noise.windowMean_eq`](../../LevyIntegration/WindowMean.lean#L94) · [`Noise.window_fromBelow_iff`](../../LevyIntegration/WindowMean.lean#L127) · [`Noise.windowOuterMean_eq`](../../LevyIntegration/WindowMean.lean#L159) · [`Noise.dominated_mean_limit`](../../LevyIntegration/WindowMean.lean#L206) · [`Noise.window_extension_iff`](../../LevyIntegration/WindowMean.lean#L235) · [`Noise.window_integrable_iff`](../../LevyIntegration/WindowMean.lean#L252)
- **Definitions and types** · [`WindowExhaustion`](../../LevyIntegration/WindowMean.lean#L27) · [`Noise.InWindow`](../../LevyIntegration/WindowMean.lean#L35) · [`Noise.WindowValue`](../../LevyIntegration/WindowMean.lean#L38) · [`Noise.windowMean`](../../LevyIntegration/WindowMean.lean#L41) · [`Noise.WindowFromBelow`](../../LevyIntegration/WindowMean.lean#L121) · [`Noise.windowOuterMean`](../../LevyIntegration/WindowMean.lean#L155) · [`Noise.WindowIntegrable`](../../LevyIntegration/WindowMean.lean#L177) · [`Noise.WindowExtension`](../../LevyIntegration/WindowMean.lean#L181)
- **Private proofs** · [`Noise.cut_support`](../../LevyIntegration/WindowMean.lean#L49) · [`Noise.cut_eventually`](../../LevyIntegration/WindowMean.lean#L54) · [`Noise.window_approx`](../../LevyIntegration/WindowMean.lean#L60) · [`Noise.approx_limit`](../../LevyIntegration/WindowMean.lean#L79) · [`Noise.test_distance_le`](../../LevyIntegration/WindowMean.lean#L187)
- **Private definitions** · [`Noise.cut`](../../LevyIntegration/WindowMean.lean#L45)
