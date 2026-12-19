import LevyIntegration
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
Use ordinary imports to examine private declarations as well as exported ones.
Select declarations by their defining module, including generated helpers.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut exported : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if (`LevyIntegration).isPrefixOf owner then
      for ax in (← Lean.collectAxioms name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} in {owner} depends on {ax}"
      checked := checked + 1
      if (`LevyIntegration).isPrefixOf name then
        exported := exported + 1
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
