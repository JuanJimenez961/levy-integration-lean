module

public import LevyIntegration.Color.Scalar
public import LevyIntegration.Rules.Tails

@[expose] public section

/-! # A uniform energy criterion for signed Gaussian coloring -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

omit [MeasurableSpace Ω] in
theorem pathEnergy_smul (H : Field d Ω) (r : ℝ) (ω : Ω) :
    pathEnergy (r • H) ω = ‖r‖ₑ ^ (2:ℕ) * pathEnergy H ω := by
  simp only [pathEnergy,energyDensity,Pi.smul_apply,smul_eq_mul,eNorm_mul,
    ENNReal.rpow_two,mul_pow]
  exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)

def BoundedTestEnergy (ξ : Noise d P) (κ : Space d → ℝ) (H : Field d Ω) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ b : ℝ≥0∞, b ≠ ∞ ∧
    ∀ S, ξ.SimpleField S → (∀ q, |S q| ≤ |H q|) →
      P {ω | b < pathEnergy (color κ S) ω} ≤ ε

/-- For a signed kernel one tests the energies of all dominated
simple fields. The thresholds must be uniform over the tests. -/
theorem bounded_test_energy_iff (W : ξ.GaussianWhite) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) :
    TestedIntegrable ξ κ H ↔ BoundedTestEnergy ξ κ H := by
  let _ := ξ.isProbability
  let U := fun Z : Ω → ℝ≥0∞ => ∃ S, ξ.SimpleField S ∧ (∀ q, |S q| ≤ |H q|) ∧
    Z = pathEnergy (color κ S)
  have hm : ∀ Z, U Z → AEMeasurable Z P := by
    rintro _ ⟨_,hs,_,rfl⟩
    exact (measurable_pathEnergy (hs.1.color hk)).aemeasurable
  have hw : Tendsto (fun r : ℝ => ‖r‖ₑ ^ (2:ℕ)) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,eNorm_zero,ENNReal.rpow_two,zero_pow (by norm_num : (2:ℕ) ≠ 0)] using
      (tendsto_id (x := 𝓝 (0:ℝ))).eNorm.ennrpow_const (2:ℝ)
  have he (r : ℝ) (b : ℝ≥0∞) : testedEnergy ξ κ (r • H) ≤ b ↔
      ∀ Z, U Z → (∫⁻ ω, min 1 (‖r‖ₑ ^ (2:ℕ) * Z ω) ∂P) ≤ b := by
    constructor
    · rintro h _ ⟨S,hs,hb,rfl⟩
      have hb' : ∀ q, |(r • S) q| ≤ |(r • H) q| := by
        intro q
        simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
        exact mul_le_mul_of_nonneg_left (hb q) (abs_nonneg _)
      simpa only [capEnergy,color_smul,pathEnergy_smul] using
        (cap_le_tested κ (hs.smul r) hb').trans h
    intro h
    refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb => ?_
    obtain ⟨he,hb'⟩ := SimpleRule.scale_test hb
    have hi := h _ ⟨_,hs.smul r⁻¹,hb',rfl⟩
    simp only [← pathEnergy_smul,← color_smul,he] at hi
    exact hi
  rw [W.tested_scaling_iff hk hκ hp,SimpleRule.tail_criterion hm hw
    (fun r h => pow_ne_zero 2 (eNorm_ne_zero.mpr h.ne'))
    (fun _ => ENNReal.pow_ne_top eNorm_ne_top) he,BoundedTestEnergy]
  apply forall_congr' fun ε => forall_congr' fun _ => exists_congr fun b => and_congr_right fun _ => ?_
  exact ⟨fun h S hs hb => h _ ⟨S,hs,hb,rfl⟩,by
    rintro h _ ⟨S,hs,hb,rfl⟩
    exact h _ hs hb⟩

theorem signed_energy_criterion (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) :
    (∃ I, (W.coloredRule a hk hκ).Extension H I) ↔
      ξ.admissible (a • H) ∧ BoundedTestEnergy ξ κ H := by
  rw [W.signed_original_criterion a hk hκ hp,W.bounded_test_energy_iff hk hκ hp]

end GaussianWhite
end LevyIntegration.Noise
