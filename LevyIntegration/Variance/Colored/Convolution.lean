module

public import LevyIntegration.Predictable
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Spatial coloring of a predictable field

We use the convention of Balan and Jiménez, X(φ) = L(φ ∗ κ).
The kernel need not be symmetric. The spatial integral is a Bochner integral.
The stochastic domain requires absolute integrability almost everywhere
since Lean totalizes integrals.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*}

/-- The spatial transform of a deterministic test function. -/
def spatial (κ φ : Space d → ℝ) (y : Space d) : ℝ :=
  ∫ x, φ x * κ (y - x)

/-- Transform in space only, leaving time and the sample unchanged. -/
def color (κ : Space d → ℝ) (H : Field d Ω) : Field d Ω :=
  fun z => spatial κ (fun x => H ((z.1.1,x),z.2)) z.1.2

/-- No global L¹ requirement on the coloring kernel. -/
def Convolvable [MeasurableSpace Ω] (κ : Space d → ℝ) (H : Field d Ω)
    (P : Measure Ω) : Prop :=
  ∀ᵐ z ∂(base d).prod P, Integrable (fun x => H ((z.1.1,x),z.2) * κ (z.1.2 - x))

theorem spatial_measurable {κ φ : Space d → ℝ} (hk : Measurable κ) (hf : Measurable φ) :
    Measurable (spatial κ φ) := by
  have h : Measurable (fun p : Space d × Space d => φ p.2 * κ (p.1 - p.2)) :=
    (hf.comp measurable_snd).mul (hk.comp (measurable_fst.sub measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

variable [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {H G : Field d Ω} {κ : Space d → ℝ}

theorem Noise.Predictable.color (hH : ξ.Predictable H) (hk : Measurable κ) :
    ξ.Predictable (LevyIntegration.color κ H) := by
  constructor
  · have h : Measurable (fun z : (ST d × Ω) × Space d =>
        H ((z.1.1.1,z.2),z.1.2) * κ (z.1.1.2 - z.2)) :=
      (hH.measurable.comp ((measurable_fst.fst.fst.prodMk measurable_snd).prodMk
        measurable_fst.snd)).mul (hk.comp (measurable_fst.fst.snd.sub measurable_snd))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  · let _ : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
    have pp := hH.predictable
    rw [← BorelSpace.measurable_eq] at pp ⊢
    have h : Measurable (fun z : ((ℝ≥0 × Ω) × Space d) × Space d =>
        H (((z.1.1.1 : ℝ),z.2),z.1.1.2) * κ (z.1.2 - z.2)) :=
      (pp.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hk.comp (measurable_fst.snd.sub measurable_snd))
    exact h.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace Ω] in
theorem color_indicator (κ : Space d → ℝ) (H : Field d Ω) (E : Set (ℝ × Ω)) :
    color κ ({z : ST d × Ω | (z.1.1,z.2) ∈ E}.indicator H) =
      {z : ST d × Ω | (z.1.1,z.2) ∈ E}.indicator (color κ H) := by
  funext z
  by_cases h : (z.1.1,z.2) ∈ E <;> simp [color, spatial, Set.indicator, h]

omit [MeasurableSpace Ω] in
theorem color_smul (κ : Space d → ℝ) (H : Field d Ω) (r : ℝ) :
    color κ (r • H) = r • color κ H := by
  funext z
  simp only [color, spatial, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem Convolvable.sub (h : Convolvable κ H P) (g : Convolvable κ G P) :
    Convolvable κ (H-G) P := by
  filter_upwards [h,g] with z hz gz
  simp only [Pi.sub_apply, sub_mul]
  exact hz.sub gz

theorem Convolvable.color_sub (h : Convolvable κ H P) (g : Convolvable κ G P) :
    color κ (H-G) =ᵐ[(base d).prod P] color κ H - color κ G := by
  filter_upwards [h,g] with z hz gz
  simp only [color, spatial, Pi.sub_apply, sub_mul, integral_sub hz gz]

end LevyIntegration
