module

public import LevyIntegration.Estimates.MixedPower
public import LevyIntegration.Characteristics.Variation

@[expose] public section

/-! # Drift normalization for an arbitrary homogeneous jump noise -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {p q : ℝ} {t : ℝ≥0} {I J : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

open MaximalInequality
variable {s : ℝ≥0}

/-- Moment assumptions on the marks alone. -/
structure HasMoment (ξ : Noise d P) (q : ℝ) : Prop where
  pos : 0 < q
  le_two : q ≤ 2
  finite : ξ.momentRate q ≠ ∞

theorem MomentAssumptions.hasMoment (h : ξ.MomentAssumptions q) : ξ.HasMoment q :=
  ⟨h.pos,h.le_two,h.finite⟩

/-- Change only the drift. The filtration and the actual point measure
are unchanged. Small powers call for uncompensated jumps. -/
def normalizedNoise (ξ : Noise d P) (q : ℝ) : Noise d P :=
  { ξ with b := -(∫ z, adjust q z z ∂ξ.ν) }

theorem HasMoment.normalized (h : ξ.HasMoment q) : (ξ.normalizedNoise q).MomentAssumptions q :=
  ⟨h.pos,h.le_two,h.finite,rfl⟩

theorem Predictable.normalized (hp : ξ.Predictable H) (q : ℝ) :
    (ξ.normalizedNoise q).Predictable H := ⟨hp.measurable,hp.predictable⟩

/-- Drift rate relative to the convention for q. -/
def residualRate (ξ : Noise d P) (q : ℝ) : ℝ := ξ.b + ∫ z, adjust q z z ∂ξ.ν

def residualMass (ξ : Noise d P) (q : ℝ) (H : Field d Ω) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, ‖ξ.residualRate q * H (y,ω)‖ₑ ∂base d

theorem drift_sub_normalized (ξ : Noise d P) (q : ℝ) (x : ℝ) :
    ξ.drift x - (ξ.normalizedNoise q).drift x = ξ.residualRate q * x := by
  simp only [drift,normalizedNoise,residualRate]
  ring

theorem HasMoment.normalized_admissible (h : ξ.HasMoment q)
    (he : ∀ᵐ ω ∂P, ξ.jumpPower q H ω ≠ ∞) : (ξ.normalizedNoise q).admissible H := by
  filter_upwards [he] with ω hω
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞) hω) ?_
  rw [jumpPower,pathPower,← lintegral_const_mul' _ _ h.finite,
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  exact lintegral_mono fun y => h.normalized.characteristic_le (H (y,ω))

theorem HasMoment.admissible_iff (h : ξ.HasMoment q) (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, ξ.jumpPower q H ω ≠ ∞) :
    ξ.admissible H ↔ ∀ᵐ ω ∂P, ξ.residualMass q H ω ≠ ∞ := by
  have hn := h.normalized_admissible he
  constructor
  · intro ha
    filter_upwards [hp.finite ha,(hp.normalized q).finite hn] with ω hu hv
    have hi := hu.1.sub hv.1
    rw [residualMass]
    simp_rw [← drift_sub_normalized]
    exact hi.hasFiniteIntegral.ne
  intro ha
  filter_upwards [ha,hn] with ω hu hv
  have hm : Measurable (fun y => (ξ.normalizedNoise q).characteristic (H (y,ω))) :=
    (ξ.normalizedNoise q).measurable_characteristic.comp (hp.measurable.comp measurable_prodMk_right)
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hv,hu⟩) ?_
  rw [residualMass,← lintegral_add_left hm]
  refine lintegral_mono fun y => ?_
  rw [characteristic,characteristic,← drift_sub_normalized,add_right_comm]
  apply add_le_add_left
  rw [add_comm]
  let x := ξ.drift (H (y,ω))
  let y := (ξ.normalizedNoise q).drift (H (y,ω))
  simpa using eNorm_add_le (x-y) y

end LevyIntegration.Noise
