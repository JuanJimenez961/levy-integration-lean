module

public import LevyIntegration.DoleansDade.Basic
public import LevyIntegration.JumpTimes

@[expose] public section

/-! # Absolutely convergent product over Poisson jump times -/

open MeasureTheory Filter Set Real
open scoped ENNReal NNReal Topology
noncomputable section

namespace LevyIntegration

def ddFactor (x : ℝ) := (1 + x) * exp (-x)

theorem ddFactor_eq {x : ℝ} (hx : 0 ≤ x) : ddFactor x = exp (-logGap x) := by
  rw [logGap, neg_sub, sub_eq_add_neg, exp_add, exp_log (by positivity)]
  rfl

theorem ddFactor_bound {x : ℝ} (hx : 0 ≤ x) : |ddFactor x - 1| ≤ logGap x := by
  rw [ddFactor_eq hx, abs_of_nonpos (sub_nonpos.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (logGap_nonneg hx))))]
  linarith [add_one_le_exp (-logGap x)]

theorem ddFactor_hasProd {ι : Type*} {x : ι → ℝ} {J : ℝ} (hn : ∀ i, 0 ≤ x i)
    (hs : HasSum (fun i => logGap (x i)) J) :
    Summable (fun i => |ddFactor (x i) - 1|) ∧
    HasProd (fun i => ddFactor (x i)) (exp (-J)) := by
  refine ⟨hs.summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ddFactor_bound (hn i)), ?_⟩
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, -logGap (x i)) atTop (𝓝 (-J)) := hs.neg
  apply ht.rexp.congr
  intro s
  rw [exp_sum]
  exact Finset.prod_congr rfl fun i _ => (ddFactor_eq (hn i)).symm

variable {d : ℕ} {μ : Measure (Mark d)} {q : Mark d → ℝ}

theorem SimpleSample.ddProduct (h : SimpleSample μ) (hn : ∀ a, 0 ≤ q a)
    (hi : Integrable (fun a => logGap (q a)) μ) :
    Summable (fun t => |ddFactor (sliceValue μ q t) - 1|) ∧
    HasProd (fun t => ddFactor (sliceValue μ q t)) (exp (-(∫ a, logGap (q a) ∂μ))) :=
  ddFactor_hasProd (fun _ => integral_nonneg hn)
    (h.hasSum_slices q (fun _ => logGap) (fun _ => logGap_zero) hi)

namespace Noise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}

/-- Fixed-time identity for an L² marked kernel. The kernel may vanish
outside any chosen time window. The factors are indexed by time. -/
theorem doleansDade_product (hq : Measurable q) (hn : ∀ a, 0 ≤ q a)
    (h₂ : MemLp q 2 ξ.intensity) :
    ∀ᵐ ω ∂P, Summable (fun t => |ddFactor (sliceValue (ξ.N ω) q t) - 1|) ∧
      ∀ M : Ω → ℝ, ξ.doleansDade q M ω =
        exp (M ω) * ∏' t, ddFactor (sliceValue (ξ.N ω) q t) := by
  filter_upwards [ξ.ae_simpleSample, (ddCorrection_bound hq hn h₂).1] with ω hs hi
  obtain ⟨ha,hp⟩ := hs.ddProduct hn hi
  refine ⟨ha, fun M => ?_⟩
  rw [hp.tprod_eq, ← exp_add, doleansDade, sub_eq_add_neg]
  rfl

end Noise
end LevyIntegration
