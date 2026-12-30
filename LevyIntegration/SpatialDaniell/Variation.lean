module

public import LevyIntegration.SpatialDaniell.Signs
import all LevyIntegration.Gaussian.CellSign
public import LevyIntegration.Color.Sign
public import LevyIntegration.Kernel.Separation

@[expose] public section

/-! # The spatial mean controls the quadratic variation -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace Spatial

variable {E : Type*} [MeasurableSpace E]

variable {d : ℕ} {μ : Measure (ℝ × E)}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {H G : Integrand E Ω} {p : (ℝ × E) × Ω → α}

namespace Transport

variable {T : Transport d μ} {B : ξ.KernelModel} {C : LocalTriplet α}
    {I J : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

open Ito GaussianWhite

variable [SigmaFinite μ]

theorem qsum_bound (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) (hx : B.IsProcess (T.pull H) X)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∫⁻ ω, min 1 (ENNReal.ofReal (qsum t (realPath X ω) n (n+1))) ∂P) ≤
      100 * T.mean B H := by
  let V := fun (i : Fin (n+1)) (ω : Ω) => delta t (realPath X ω) n i
  refine le_trans (lintegral_mono ?_) (sign_cap_bound V ?_)
  · intro ω
    simp only [qsum,← Fin.sum_univ_eq_sum_range]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    refine min_le_min le_rfl (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  intro s
  have hi := signed_integral hx ht s
  exact ⟨aemeasurable_const.min hi.measurable.eNorm,
    mean_bound h (signed_predictable hp t n s) hi (signed_dom ht s)⟩

theorem variation_bound (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) (ha : B.Admissible (T.pull H)) :
    B.VariationBound (T.pull H) (T.mean B H) := by
  obtain ⟨X,hx,had,hc⟩ := ha.locally.exists_cadlag (T.pull_predictable hp)
  intro t ht
  have hv := hx.gridVariation (hc.mono fun _ hh => hh.isRightContinuous) (show 0 < (t:ℝ) from ht)
  exact SimpleRule.variation_bound_of_qsum had hv (qsum_bound h hp hx ht)

end Transport
end Spatial
end LevyIntegration
