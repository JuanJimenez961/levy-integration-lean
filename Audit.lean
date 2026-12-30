import LevyIntegration
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.Meta.Eqns

/-!
Use ordinary imports to examine private declarations as well as exported ones.
Select declarations by their defining module, including generated helpers.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut sources := 1
  for p in ← (System.FilePath.mk "LevyIntegration").walkDir do
    unless p.extension == some "lean" do continue
    let key := (String.intercalate "." (p.withExtension "").components).toName
    unless (env.getModuleIdx? key).isSome do
      throwError "Missing root import for {key} from {p}"
    sources := sources + 1
  let modules := env.header.moduleNames.filter (fun n => (`LevyIntegration).isPrefixOf n)
  unless modules.size == sources do
    throwError "Expected {sources} source modules, found {modules.size} in the import graph"
  logInfo m!"All {sources} project modules are present in the import graph."
  -- Different modules can trigger generation of the same equation
  -- theorem. Check all remaining names in the original per-module tables.
  let mut owners : Std.HashMap Name (Name × ConstantInfo) := {}
  for modName in env.header.moduleNames, md in env.header.moduleData do
    unless (`LevyIntegration).isPrefixOf modName do continue
    for ci in md.constants do
      if let some (prev, original) := owners[ci.name]? then
        unless ci.isTheorem && original.isTheorem &&
            (Meta.declFromEqLikeName env ci.name).isSome &&
            ci.type == original.type && ci.value? true == original.value? true do
          throwError "Duplicate declaration {ci.name} in {prev} and {modName}"
      owners := owners.insert ci.name (modName, ci)
  let mut checked : Nat := 0
  let mut exported : Nat := 0
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if (`LevyIntegration).isPrefixOf owner then
      if let .axiomInfo _ := ci then
        throwError "Project axiom {name} in {owner}"
      if ci.isUnsafe || ci.isPartial then
        unless [`LevyIntegration.Noise.upper._unsafe_rec,
                `LevyIntegration.pastGrid._unsafe_rec].contains name do
          throwError "Unexpected unsafe or partial declaration {name} in {owner}"
      for ax in (← Lean.collectAxioms name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} in {owner} depends on {ax}"
      checked := checked + 1
      if (`LevyIntegration).isPrefixOf name then
        exported := exported + 1
  unless checked == owners.size do
    throwError "Found {owners.size} distinct project names but audited {checked}"
  if exported == 0 then throwError "no declarations found"
  logInfo m!"Checked {checked} declarations in LevyIntegration, including {exported} under the public namespace."

#print axioms LevyIntegration.Noise.compensation
#print axioms LevyIntegration.Noise.Predictable.finite
#print axioms LevyIntegration.Noise.isometry
#print axioms LevyIntegration.Noise.linear
#print axioms LevyIntegration.Noise.local_moment
#print axioms LevyIntegration.Noise.integral_exists_measurable
#print axioms LevyIntegration.Noise.integral_iff_canonical
#print axioms LevyIntegration.Noise.basis_sum
#print axioms LevyIntegration.Noise.probability_le_capped_characteristic
#print axioms LevyIntegration.Noise.integral_iff_extension
#print axioms LevyIntegration.Noise.Extension.unique
#print axioms LevyIntegration.Noise.extension_exists
#print axioms LevyIntegration.Noise.compensated_power
#check LevyIntegration.Noise.daniell_criterion
#check LevyIntegration.Noise.DaniellIntegrable.admissible
#check LevyIntegration.Noise.Extension.tendsto
#print axioms LevyIntegration.Noise.sample_mean
#print axioms LevyIntegration.Noise.intensity_finite_of_sample
#print axioms LevyIntegration.Noise.bad_drift_le_mean
#print axioms LevyIntegration.Noise.DaniellIntegrable.admissible
#print axioms LevyIntegration.Noise.daniell_criterion
#print axioms LevyIntegration.Noise.Extension.tendsto
#print axioms LevyIntegration.Noise.extension_iff_integral
#print axioms LevyIntegration.Noise.extension_iff_canonical
#print axioms LevyIntegration.Noise.windowMean_eq
#print axioms LevyIntegration.Noise.windowOuterMean_eq
#print axioms LevyIntegration.Noise.window_integrable_iff
#print axioms LevyIntegration.Noise.window_extension_iff

open LevyIntegration MeasureTheory in
example {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : LevyIntegration.Field d Ω} (hH : ξ.Predictable H) :
    ξ.DaniellIntegrable H ↔ ξ.admissible H :=
  Noise.daniell_integrable_iff hH

-- General algebra and distributional properties
#print axioms LevyIntegration.Noise.isIntegral_integralLinear
#print axioms LevyIntegration.Noise.integralOn_iUnion
#print axioms LevyIntegration.Noise.IsIntegral.phase_deterministic
#print axioms LevyIntegration.Noise.BasisValue.charFun
#print axioms LevyIntegration.Noise.BasisValue.iIndepFun

-- Time localization, independently of the finite-variance assumption
#print axioms LevyIntegration.Noise.LocallyAdmissible.cutoff_ucp
#print axioms LevyIntegration.Noise.LocallyAdmissible.exists_cadlag_stopped
#print axioms LevyIntegration.Noise.IsIntegralProcess.stopped_indistinguishable
#print axioms LevyIntegration.Noise.IsIntegralProcess.stoppedValue

-- Finite variance
#print axioms LevyIntegration.Noise.CompensatedL2.energy_eq
#print axioms LevyIntegration.Noise.White.integral_iff
#print axioms LevyIntegration.Noise.White.basis_covariance
#print axioms LevyIntegration.Noise.White.norm_integralL2
#print axioms LevyIntegration.Noise.White.cadlag_martingale
#print axioms LevyIntegration.Noise.Predictable.varianceProcess_predictable
#print axioms LevyIntegration.Noise.varianceProcess_paths
#print axioms LevyIntegration.Noise.White.colored_iff_compensated
#print axioms LevyIntegration.Noise.ColoredIntegral.isometry
#print axioms LevyIntegration.Noise.ColorValue.kernel_covariance
#print axioms LevyIntegration.Noise.White.norm_coloredL2
#print axioms LevyIntegration.Noise.White.coloredL2_limit
#print axioms LevyIntegration.Noise.White.colored_cadlag
#print axioms LevyIntegration.Noise.ColoredProcess.stopped_indistinguishable
#print axioms LevyIntegration.Noise.ColoredProcess.stoppedValue

-- Marked processes and jump calculus
#print axioms LevyIntegration.Noise.ae_simpleSample
#print axioms LevyIntegration.Noise.RealPredictable.exists_marked_process
#print axioms LevyIntegration.Noise.RealPredictable.marked_martingale
#print axioms LevyIntegration.Noise.RealPredictable.ito_finiteVariation
#print axioms LevyIntegration.Ito.summable_jumpRemainder
#print axioms LevyIntegration.Noise.RealPredictable.exists_ito_jumps
#print axioms LevyIntegration.Noise.ddCorrection_bound
#print axioms LevyIntegration.Noise.RealPredictable.exists_doleansDade_process
#print axioms LevyIntegration.Noise.RealPredictable.doleansDade_log_process
#print axioms LevyIntegration.ddFactor_signed
#print axioms LevyIntegration.Noise.RealPredictable.exists_signed_product
#print axioms LevyIntegration.Noise.RealPredictable.ito_L2
#print axioms LevyIntegration.Noise.RealPredictable.ito_scalar
#print axioms LevyIntegration.Noise.RealPredictable.ito_C2
#print axioms LevyIntegration.Noise.IsLocalMarkedIntegral.unique

-- Daniell rules and Gaussian integrators
#print axioms LevyIntegration.Noise.levyRule_extension
#print axioms LevyIntegration.Noise.SimpleRule.Extension.unique
#print axioms LevyIntegration.Noise.noJumps
#print axioms LevyIntegration.Noise.GaussianWhite.extension_iff
#print axioms LevyIntegration.Noise.GaussianWhite.Integral.gaussian
#print axioms LevyIntegration.Noise.GaussianWhite.ColoredIntegral.covariance
#print axioms LevyIntegration.Noise.GaussianWhite.ColoredIntegral.gaussian
#print axioms LevyIntegration.Noise.GaussianWhite.test_exists
#print axioms LevyIntegration.Noise.GaussianWhite.colored_test_exists
#print axioms LevyIntegration.Noise.GaussianWhite.ColoredIntegral.test_covariance
#print axioms LevyIntegration.Noise.RealPredictable.ito_exp

-- Stochastic exponential, continuous covariation and Gaussian construction
#print axioms LevyIntegration.Noise.RealPredictable.doleansDade_equation
#print axioms LevyIntegration.Noise.SolvesDD.unique
#print axioms LevyIntegration.Noise.RealPredictable.exists_unique_doleansDade
#print axioms LevyIntegration.Ito.ContinuousBracket.continuous_entry
#print axioms LevyIntegration.Ito.HasRawCovariation.ito
#print axioms LevyIntegration.Ito.CovariationInMeasure.ito_limit
#print axioms LevyIntegration.Ito.CovariationInMeasure.ito
#print axioms LevyIntegration.Noise.GaussianConstruction.predictable_density
#print axioms LevyIntegration.Noise.GaussianData.exists_isometry
#print axioms LevyIntegration.Noise.Isonormal.toGaussianWhite
#print axioms LevyIntegration.Noise.Isonormal.integral_deterministic
#print axioms LevyIntegration.Noise.GaussianWhite.extension_of_finite_pathEnergy
#print axioms LevyIntegration.Noise.GaussianWhite.LocalIntegral.stabilizes
#print axioms LevyIntegration.Noise.GaussianWhite.exists_local_colored
#print axioms LevyIntegration.Noise.MixedBasis.Value.iIndepFun
#print axioms LevyIntegration.Noise.MixedBasis.Value.countably_additive
#print axioms LevyIntegration.Noise.MixedBasis.Value.charFun
#print axioms LevyIntegration.Noise.MixedBasis.exists_extension
#print axioms LevyIntegration.Ito.rawAlong_of_bracketError
#print axioms LevyIntegration.Ito.RawCovariationInMeasure.weighted
#print axioms LevyIntegration.Ito.RawCovariationInMeasure.ito
#print axioms LevyIntegration.Noise.GaussianWhite.pathEnergy_le_mean
#print axioms LevyIntegration.Noise.GaussianWhite.mean_le_capped_pathEnergy
#print axioms LevyIntegration.Noise.GaussianWhite.daniell_integrable_iff
#print axioms LevyIntegration.Noise.GaussianWhite.daniell_criterion
#print axioms LevyIntegration.Noise.GaussianWhite.daniell_iff_local
#print axioms LevyIntegration.Noise.GaussianWhite.colored_daniell_criterion
#print axioms LevyIntegration.Noise.GaussianWhite.colored_extension_iff_local
#print axioms LevyIntegration.Noise.GaussianWhite.cell_covariation_L1
#print axioms LevyIntegration.Noise.GaussianWhite.cell_local_covariation_inMeasure
#print axioms LevyIntegration.Noise.GaussianWhite.mixed_cell_mean_le
#print axioms LevyIntegration.Noise.GaussianWhite.pathEnergy_le_of_cells
#print axioms LevyIntegration.Noise.GaussianWhite.capped_energy_le_mixed
#print axioms LevyIntegration.Noise.GaussianWhite.mixed_daniell_integrable_iff
#print axioms LevyIntegration.Noise.MixedBasis.daniell_criterion
#print axioms LevyIntegration.Noise.Isonormal.toMixedBasis
#print axioms LevyIntegration.Noise.GaussianWhite.continuous_local_martingale
#print axioms LevyIntegration.Noise.MixedBasis.process_criterion
#print axioms LevyIntegration.Noise.MixedBasis.rawCovariation
#print axioms LevyIntegration.Noise.MixedBasis.ito
#print axioms LevyIntegration.Noise.GaussianWhite.colored_ito
#print axioms LevyIntegration.Noise.jump_ito
#print axioms LevyIntegration.Noise.IntegralLaws.gradient
#print axioms LevyIntegration.Noise.MixedBasis.ito_of_fields
#print axioms LevyIntegration.Noise.GaussianWhite.colored_ito_process
#print axioms LevyIntegration.Noise.exists_jump_ito_process
#print axioms LevyIntegration.Noise.jumpCompensator_formula
#print axioms LevyIntegration.Noise.MixedBasis.characteristics
#print axioms LevyIntegration.Noise.MixedBasis.IsProcess.canonical_decomposition
#print axioms LevyIntegration.Noise.MixedBasis.IsProcess.local_square
#print axioms LevyIntegration.Noise.characteristics
#print axioms LevyIntegration.Fubini.exchange
#print axioms LevyIntegration.Noise.GaussianWhite.fubini
#print axioms LevyIntegration.Noise.GaussianWhite.colored_fubini
#print axioms LevyIntegration.Noise.compensated_fubini
#print axioms LevyIntegration.Noise.sample_fubini
#print axioms LevyIntegration.Noise.integral_of_split
#print axioms LevyIntegration.Noise.jump_fubini
#print axioms LevyIntegration.Noise.MixedBasis.fubini
#print axioms LevyIntegration.Noise.MixedBasis.fubini_of_envelope
#print axioms LevyIntegration.Noise.GaussianWhite.colored_fubini_of_envelope

#print axioms LevyIntegration.Exponential.LocalSum.unique
#print axioms LevyIntegration.Noise.MixedBasis.IsProcess.formula
#print axioms LevyIntegration.Noise.MixedBasis.IsProcess.doleansDade_equation
#print axioms LevyIntegration.Noise.MixedBasis.SolvesExponential.jumps
#print axioms LevyIntegration.Noise.MixedBasis.SolvesExponential.unique
#print axioms LevyIntegration.Noise.MixedBasis.exists_unique_doleansDade

#print axioms LevyIntegration.Noise.future_restriction
#print axioms LevyIntegration.Noise.GaussianWhite.joint_future
#print axioms LevyIntegration.Noise.GaussianWhite.independent_jump_vector
#print axioms LevyIntegration.Noise.Isonormal.mixedBasis
#print axioms LevyIntegration.Noise.MixedBasis.IsIntegral.future_vector
#print axioms LevyIntegration.Noise.MixedBasis.IsIntegral.phase_future

#print axioms LevyIntegration.Noise.IsIntegralProcess.jumpExponential_eq
#print axioms LevyIntegration.Noise.exists_unique_jump_exponential
#print axioms LevyIntegration.Noise.GaussianWhite.exists_unique_exponential
#print axioms LevyIntegration.Noise.GaussianWhite.exists_unique_colored_exponential

#print axioms LevyIntegration.Noise.orthogonal_gridBV
#print axioms LevyIntegration.Noise.GaussianWhite.Integral.orthogonal
#print axioms LevyIntegration.Noise.GaussianWhite.IsProcess.orthogonal_marked
#print axioms LevyIntegration.Noise.MixedBasis.IsIntegral.covariance
#print axioms LevyIntegration.Noise.MixedBasis.norm_integralL2
#print axioms LevyIntegration.Noise.MixedBasis.IsProcess.product_martingale
#print axioms LevyIntegration.Noise.MixedBasis.IsProcess.product_local_martingale
#print axioms LevyIntegration.Noise.MixedBasis.local_martingale_of_energy

#print axioms LevyIntegration.MaximalInequality.doob
#print axioms LevyIntegration.MaximalInequality.fractional_bound
#print axioms LevyIntegration.Noise.StoppedMoment.maximal
#print axioms LevyIntegration.Noise.GaussianWhite.IsProcess.maximal_fractional
#print axioms LevyIntegration.Noise.MixedBasis.IsProcess.maximal_L2
#print axioms LevyIntegration.Noise.MixedBasis.IsProcess.maximal_fractional

#print axioms LevyIntegration.Noise.MomentAssumptions.martingale
#print axioms LevyIntegration.Noise.MomentAssumptions.maximal_small
#print axioms LevyIntegration.Noise.MomentAssumptions.maximal_power
#print axioms LevyIntegration.Noise.MixedBasis.maximal_power

#print axioms LevyIntegration.Noise.HasMoment.admissible_iff
#print axioms LevyIntegration.Noise.MixedBasis.maximal_with_drift

#print axioms LevyIntegration.Noise.GaussianWhite.pair_daniell_iff
#print axioms LevyIntegration.Noise.GaussianWhite.pair_process_criterion
#print axioms LevyIntegration.Noise.GaussianWhite.pair_rawCovariation
#print axioms LevyIntegration.Noise.GaussianWhite.pair_ito_of_fields
#print axioms LevyIntegration.Noise.GaussianWhite.pair_characteristics
#print axioms LevyIntegration.Noise.GaussianWhite.PairIntegral.covariance
#print axioms LevyIntegration.Noise.GaussianWhite.pair_fubini_of_envelopes
#print axioms LevyIntegration.Noise.GaussianWhite.pair_maximal_with_drift

#print axioms LevyIntegration.Source.Gaussian.coord_law
#print axioms LevyIntegration.Source.Gaussian.covariance_coord
#print axioms LevyIntegration.Source.Gaussian.operator
#print axioms LevyIntegration.Source.Gaussian.isonormal
#print axioms LevyIntegration.Source.Gaussian.continuous_process
#print axioms LevyIntegration.Source.Gaussian.colored_process

#print axioms LevyIntegration.Source.PoissonDriver.hits_augmented
#print axioms LevyIntegration.Source.PoissonDriver.noise
#print axioms LevyIntegration.Source.IndependentExtension.basis
#print axioms LevyIntegration.Source.IndependentExtension.lift_predictable
#print axioms LevyIntegration.Source.IndependentExtension.lift_process

#print axioms LevyIntegration.Source.Poisson.spec
#print axioms LevyIntegration.Source.Poisson.Spec.indep_regions
#print axioms LevyIntegration.Source.Poisson.Spec.conditional
#print axioms LevyIntegration.Source.Poisson.driver
#print axioms LevyIntegration.Source.sigmaFinite_of_jumpMoment
#print axioms LevyIntegration.Source.Triplet.basis
#print axioms LevyIntegration.Source.Triplet.levy_khintchine
#print axioms LevyIntegration.Source.Triplet.independently_scattered
#print axioms LevyIntegration.Source.Triplet.countably_additive
#print axioms LevyIntegration.Source.Triplet.process_criterion

#print axioms LevyIntegration.Noise.GaussianWhite.PairProcess.formula
#print axioms LevyIntegration.Noise.GaussianWhite.PairProcess.doleansDade_equation
#print axioms LevyIntegration.Noise.GaussianWhite.SolvesPairExponential.jumps
#print axioms LevyIntegration.Noise.GaussianWhite.SolvesPairExponential.unique
#print axioms LevyIntegration.Noise.GaussianWhite.exists_unique_pair_doleansDade
#print axioms LevyIntegration.Noise.MixedBasis.solves_pair_iff

#print axioms LevyIntegration.Noise.SimpleRule.DaniellIntegrable.exists_extension
#print axioms LevyIntegration.Noise.SimpleRule.Extension.tendsto
#print axioms LevyIntegration.Noise.GaussianWhite.colored_original_criterion
#print axioms LevyIntegration.Noise.GaussianWhite.pure_colored_original_iff
#print axioms LevyIntegration.Noise.GaussianWhite.signed_original_criterion
#print axioms LevyIntegration.Noise.GaussianWhite.signed_original_iff

#print axioms LevyIntegration.Noise.SimpleRule.OrderContinuousOnSimple.mean_add_le
#print axioms LevyIntegration.Noise.SimpleRule.DaniellIntegrable.dominated
#print axioms LevyIntegration.Noise.SimpleRule.Extension.smul
#print axioms LevyIntegration.Noise.SimpleRule.Extension.countably_additive
#print axioms LevyIntegration.Noise.SimpleRule.associativity
#print axioms LevyIntegration.Noise.GaussianWhite.tested_criterion

#print axioms LevyIntegration.Noise.SimpleRule.IsProcess.associativity
#print axioms LevyIntegration.Noise.SimpleRule.IsProcess.stopped
#print axioms LevyIntegration.Noise.SimpleRule.IsProcess.ucp
#print axioms LevyIntegration.Noise.GaussianWhite.exists_colorLimit
#print axioms LevyIntegration.Noise.GaussianWhite.signed_completed_iff
#print axioms LevyIntegration.Noise.GaussianWhite.LocalColorLimit.unique
#print axioms LevyIntegration.Noise.GaussianWhite.original_process_criterion
#print axioms LevyIntegration.Noise.GaussianWhite.pure_original_process_criterion
#print axioms LevyIntegration.Noise.GaussianWhite.original_ito_of_fields
#print axioms LevyIntegration.Noise.GaussianWhite.exists_unique_original_doleansDade

#print axioms LevyIntegration.Noise.SimpleRule.IsProcess.upcrossings
#print axioms LevyIntegration.Noise.SimpleRule.IsProcess.regularize
#print axioms LevyIntegration.Noise.SimpleRule.process_criterion
#print axioms LevyIntegration.Noise.SimpleRule.Regular.weighted
#print axioms LevyIntegration.Noise.levyRule_regular
#print axioms LevyIntegration.Noise.GaussianWhite.regular
#print axioms LevyIntegration.Noise.MixedBasis.regular
#print axioms LevyIntegration.Noise.GaussianWhite.colored_regular

#print axioms LevyIntegration.Projection.analytic
#print axioms LevyIntegration.Projection.project
#print axioms LevyIntegration.Noise.SimpleRule.Extension.path_locality
#print axioms LevyIntegration.Noise.SimpleRule.DaniellIntegrable.of_pathDominated
#print axioms LevyIntegration.Noise.SimpleRule.DaniellIntegrable.path_limit
#print axioms LevyIntegration.Noise.SimpleRule.Regular.laws
#print axioms LevyIntegration.Noise.SimpleRule.IsProcess.stoppedValue

#print axioms LevyIntegration.Noise.SimpleRule.IsProcess.left_sums_ucp
#print axioms LevyIntegration.Noise.SimpleRule.IsProcess.gridVariation
#print axioms LevyIntegration.Noise.SimpleRule.IsProcess.squareClock
#print axioms LevyIntegration.Ito.SquareClock.split
#print axioms LevyIntegration.Ito.MatrixClocks.polarized
#print axioms LevyIntegration.Noise.SimpleRule.Regular.exists_bracket
#print axioms LevyIntegration.Noise.SimpleRule.Regular.ito_of_fields

#print axioms LevyIntegration.Noise.SimpleRule.firstExit_stopping
#print axioms LevyIntegration.Noise.SimpleRule.IsProcess.zero_of_lag_bound
#print axioms LevyIntegration.Noise.SimpleRule.SolvesExponential.unique

#print axioms LevyIntegration.Ito.HasRawCovariationAlong.positive_increment
#print axioms LevyIntegration.Ito.Bracket.Represents.unique
#print axioms LevyIntegration.Ito.Bracket.Represents.positive
#print axioms LevyIntegration.Ito.Bracket.variation
#print axioms LevyIntegration.Noise.matrixBracket_adapted
#print axioms LevyIntegration.Noise.matrixBracket_predictable
#print axioms LevyIntegration.Exponential.forward_rule

#print axioms LevyIntegration.Noise.SimpleRule.IsProcess.doleansDade_formula
#print axioms LevyIntegration.Noise.SimpleRule.IsProcess.doleansDade_equation
#print axioms LevyIntegration.Noise.SimpleRule.Regular.exists_unique_doleansDade

#print axioms LevyIntegration.Noise.RealPredictable.exists_localCompensated
#print axioms LevyIntegration.Noise.LocalCompensated.sub
#print axioms LevyIntegration.Noise.RealPredictable.reverse_cap
#print axioms LevyIntegration.Noise.local_marked_criterion
#print axioms LevyIntegration.Noise.RealPredictable.markedJump_process
#print axioms LevyIntegration.Noise.RealPredictable.marked_grid

#print axioms LevyIntegration.Noise.KernelModel.mean_tendsto_iff
#print axioms LevyIntegration.Noise.KernelModel.daniell_criterion
#print axioms LevyIntegration.Noise.KernelModel.extension_iff
#print axioms LevyIntegration.Noise.KernelModel.process_criterion
#print axioms LevyIntegration.Noise.KernelModel.IsProcess.gridVariation
#print axioms LevyIntegration.Noise.KernelModel.IsProcess.jumps
#print axioms LevyIntegration.Noise.KernelModel.associativity
#print axioms LevyIntegration.Noise.MixedBasis.kernel_integral_iff
#print axioms LevyIntegration.Noise.MixedBasis.kernel_process_iff
#print axioms LevyIntegration.Noise.MixedBasis.kernel_mean

#print axioms LevyIntegration.Noise.KernelModel.weighted_integral
#print axioms LevyIntegration.Noise.KernelModel.exists_normalizer
#print axioms LevyIntegration.Noise.KernelModel.normalized_regular
#print axioms LevyIntegration.Noise.KernelModel.laws
#print axioms LevyIntegration.Noise.KernelModel.full_process_criterion
#print axioms LevyIntegration.Noise.KernelModel.IsProcess.stoppedValue
#print axioms LevyIntegration.Noise.KernelModel.weighted_mean
#print axioms LevyIntegration.Noise.KernelModel.mean_iff_cap
#print axioms LevyIntegration.Noise.KernelModel.full_integrable_iff
#print axioms LevyIntegration.Noise.KernelModel.full_extension_iff
#print axioms LevyIntegration.Noise.KernelModel.full_daniell_criterion
#print axioms LevyIntegration.Noise.KernelModel.full_associativity
#print axioms LevyIntegration.Noise.KernelModel.rawCovariation
#print axioms LevyIntegration.Noise.KernelModel.ito_of_fields
#print axioms LevyIntegration.Noise.KernelModel.matrix_represents
#print axioms LevyIntegration.Noise.KernelModel.IsProcess.doleansDade_formula
#print axioms LevyIntegration.Noise.KernelModel.IsProcess.doleansDade_equation
#print axioms LevyIntegration.Noise.KernelModel.exists_unique_doleansDade

#print axioms LevyIntegration.Noise.LocalCompensated.tendsto
#print axioms LevyIntegration.Noise.IsLocalMarkedIntegral.stopped
#print axioms LevyIntegration.Noise.IsLocalMarkedIntegral.locally_square_martingale
#print axioms LevyIntegration.Noise.GaussianWhite.IsProcess.joint_local
#print axioms LevyIntegration.Noise.isJumpCompensator_jumpImage

#print axioms LevyIntegration.Noise.KernelModel.IsProcess.truncated_split
#print axioms LevyIntegration.Noise.KernelModel.IsProcess.local_square
#print axioms LevyIntegration.Noise.KernelModel.IsProcess.decomposition
#print axioms LevyIntegration.Noise.KernelModel.compensator_formula
#print axioms LevyIntegration.Noise.KernelModel.characteristics

#print axioms LevyIntegration.Noise.MarkedJump.phase_deterministic
#print axioms LevyIntegration.Noise.MarkedJump.future_measurable
#print axioms LevyIntegration.Noise.KernelModel.IsIntegral.countably_additive

#print axioms LevyIntegration.LevyKernel.integrable_iff
#print axioms LevyIntegration.LevyKernel.components_iff
#print axioms LevyIntegration.LevyKernel.scaled_exponent
#print axioms LevyIntegration.LevyKernel.integrated_charFun_pi
#print axioms LevyIntegration.LevyKernel.phase_future
#print axioms LevyIntegration.LevyKernel.independently_scattered
#print axioms LevyIntegration.LevyKernel.window_iff
#print axioms LevyIntegration.LevyKernel.levy_khintchine
#print axioms LevyIntegration.LevyKernel.value_independent
#print axioms LevyIntegration.LevyKernel.countably_additive

#print axioms LevyIntegration.IndependentSeries.tendsto_ae
#print axioms LevyIntegration.LevyKernel.countably_additive_ae
#print axioms LevyIntegration.Source.Triplet.countably_additive_ae

#print axioms LevyIntegration.Randomization.reference_levy
#print axioms LevyIntegration.JumpKernel.sum_blocks
#print axioms LevyIntegration.JumpKernel.sample_measurable
#print axioms LevyIntegration.JumpKernel.sample_law
#print axioms LevyIntegration.JumpKernel.sample_integral
#print axioms LevyIntegration.JumpKernel.sample_lintegral

#print axioms LevyIntegration.LocalTriplet.rate_measurable
#print axioms LevyIntegration.LocalTriplet.exponent_measurable
#print axioms LevyIntegration.LocalTriplet.daniell_criterion
#print axioms LevyIntegration.LocalTriplet.process_criterion
#print axioms LevyIntegration.LocalTriplet.integrated_charFun_pi
#print axioms LevyIntegration.LocalTriplet.levy_khintchine
#print axioms LevyIntegration.LocalTriplet.value_independent
#print axioms LevyIntegration.LocalTriplet.countably_additive_ae
#print axioms LevyIntegration.LocalTriplet.predictable_daniell_criterion
#print axioms LevyIntegration.LocalTriplet.predictable_process_criterion
#print axioms LevyIntegration.LocalTriplet.predictable_characteristics

#print axioms LevyIntegration.Spatial.sample_space
#print axioms LevyIntegration.Spatial.Transport.exists_kernel

#print axioms LevyIntegration.Spatial.Transport.pull_predictable
#print axioms LevyIntegration.Spatial.Transport.random_daniell_criterion
#print axioms LevyIntegration.Spatial.Transport.random_process_criterion
#print axioms LevyIntegration.Spatial.Transport.integral_criterion
#print axioms LevyIntegration.Spatial.Transport.process_criterion
#print axioms LevyIntegration.Spatial.Transport.charFun_pi
#print axioms LevyIntegration.Spatial.Transport.independently_scattered
#print axioms LevyIntegration.Spatial.Transport.control_preimage
#print axioms LevyIntegration.Spatial.Transport.levy_khintchine
#print axioms LevyIntegration.Spatial.Transport.value_independent
#print axioms LevyIntegration.Spatial.Transport.countably_additive_ae

#print axioms LevyIntegration.Spatial.Transport.represents_random
#print axioms LevyIntegration.Spatial.Transport.represents_model
#print axioms LevyIntegration.Spatial.Transport.approximation
#print axioms LevyIntegration.Spatial.Transport.variation_bound
#print axioms LevyIntegration.Spatial.Transport.cap_le
#print axioms LevyIntegration.Spatial.Transport.mean_iff_cap
#print axioms LevyIntegration.Spatial.Transport.spatial_extension_iff
#print axioms LevyIntegration.Spatial.Transport.intrinsic_criterion
#print axioms LevyIntegration.Spatial.Transport.extension_criterion
#print axioms LevyIntegration.Spatial.Transport.intrinsic_integrable_iff
#print axioms LevyIntegration.Spatial.Transport.intrinsic_extension_iff
#print axioms LevyIntegration.Spatial.Transport.intrinsic_process_iff

#print axioms LevyIntegration.JumpKernel.ofMark
#print axioms LevyIntegration.JumpKernel.scaled_law
#print axioms LevyIntegration.JumpKernel.scaled_zero
#print axioms LevyIntegration.LocalTriplet.weighted_rate
#print axioms LevyIntegration.LocalTriplet.weighted_exponent

#print axioms LevyIntegration.Spatial.Transport.ofKernel_fiberwise
#print axioms LevyIntegration.Spatial.Transport.ofMeasure_fiberwise
#print axioms LevyIntegration.Spatial.Transport.Represents.weighted
#print axioms LevyIntegration.Spatial.Transport.weighted_integrable_iff
#print axioms LevyIntegration.Spatial.Transport.weighted_mean
#print axioms LevyIntegration.Spatial.Transport.associativity

#print axioms LevyIntegration.Spatial.Transport.Represents.locally
#print axioms LevyIntegration.Spatial.Transport.IsIntegral.add
#print axioms LevyIntegration.Spatial.Transport.IsIntegral.agree
#print axioms LevyIntegration.Spatial.Transport.IsIntegral.dominated
#print axioms LevyIntegration.Spatial.Transport.IsIntegral.tendsto_of_dominated
#print axioms LevyIntegration.Spatial.Transport.IsIntegral.countably_additive
#print axioms LevyIntegration.Spatial.Transport.IsProcess.stoppedValue
#print axioms LevyIntegration.Spatial.Transport.IsProcess.indistinguishable
#print axioms LevyIntegration.Spatial.Transport.Represents.driftProcess
#print axioms LevyIntegration.Spatial.Transport.Represents.bracket
#print axioms LevyIntegration.Spatial.Transport.Represents.density
#print axioms LevyIntegration.Spatial.Transport.Represents.characteristics
#print axioms LevyIntegration.Spatial.Transport.Represents.ito_of_fields
#print axioms LevyIntegration.Spatial.Transport.Represents.exists_unique_doleansDade
#print axioms LevyIntegration.Spatial.Transport.characteristics
#print axioms LevyIntegration.Spatial.Transport.ito_of_fields
#print axioms LevyIntegration.Spatial.Transport.exists_unique_doleansDade

#print axioms LevyIntegration.Noise.KernelModel.Truncation.integral
#print axioms LevyIntegration.Noise.KernelModel.fubini
#print axioms LevyIntegration.Noise.KernelModel.local_fubini
#print axioms LevyIntegration.Noise.KernelModel.integral_of_bounded
#print axioms LevyIntegration.Noise.KernelModel.fubini_of_bounded
#print axioms LevyIntegration.Noise.KernelModel.fubini_of_envelope
#print axioms LevyIntegration.Noise.KernelModel.daniell_fubini

#print axioms LevyIntegration.Noise.LocalCompensated.change_truncation
#print axioms LevyIntegration.Noise.MixedBasis.fubini_of_admissible

#print axioms LevyIntegration.Spatial.Transport.Represents.fubini_of_envelope
#print axioms LevyIntegration.Spatial.Transport.Represents.daniell_fubini
#print axioms LevyIntegration.Spatial.Transport.fubini_of_envelope

#print axioms LevyIntegration.exists_uniform_subseq_of_ucp
#print axioms LevyIntegration.Noise.SimpleRule.maximal_of_stopped
#print axioms LevyIntegration.Noise.KernelModel.IsProcess.maximal
#print axioms LevyIntegration.Noise.KernelModel.IsProcess.ucp
#print axioms LevyIntegration.Noise.KernelModel.IsProcess.stopped
#print axioms LevyIntegration.Spatial.Transport.Represents.maximal
#print axioms LevyIntegration.Spatial.Transport.Represents.ucp
#print axioms LevyIntegration.Spatial.Transport.Represents.uniform_approximation
#print axioms LevyIntegration.Spatial.Transport.IsProcess.uniform_approximation

#print axioms LevyIntegration.Noise.daniell_scaling_iff
#print axioms LevyIntegration.Noise.SimpleRule.OrderContinuousOnSimple.square_summable
#print axioms LevyIntegration.Noise.SimpleRule.OrderContinuousOnSimple.scaling_iff
#print axioms LevyIntegration.Noise.SimpleRule.OrderContinuousOnSimple.bounded_iff
#print axioms LevyIntegration.Noise.GaussianWhite.tested_scaling_iff
#print axioms LevyIntegration.Noise.GaussianWhite.signed_energy_criterion
#print axioms LevyIntegration.Noise.KernelModel.scaling_iff

#print axioms LevyIntegration.Spatial.Transport.scaling_iff
#print axioms LevyIntegration.Spatial.Transport.intrinsic_scaling_iff
