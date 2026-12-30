module

public import LevyIntegration.Rules.Pathwise
public import LevyIntegration.Regularity.Rules
import all LevyIntegration.Process.StoppedValue

@[expose] public section

/-! # Localization of Daniell integrals without deterministic bounds -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

/-- Agreement need only hold eventually on each sample, and the fields
need no common deterministic support. -/
theorem of_eventually_equal (hd : D.OrderContinuousOnSimple) (hl : D.Local)
    (hp : ξ.Predictable H) (hf : ∀ n, D.Integral (F n) (K n))
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ y, H (y,ω) = F n (y,ω)) :
    ∃ I, D.Integral H I ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop, I ω = K n ω := by
  have hi := hd.closed hp (fun n => (hf n).1) (fun n => (hf n).2.integrable)
    (hl.eventually_zero (fun n => hp.sub (hf n).1)
      (he.mono fun _ h => h.mono fun _ hn y => sub_eq_zero.mpr (hn y)))
  obtain ⟨I,hI⟩ := hi.exists_extension hp
  refine ⟨I,⟨hp,hI⟩,?_⟩
  filter_upwards [he,ae_all_iff.mpr fun n =>
    hI.path_locality (hf n).2 hd hl hp (hf n).1] with ω hω h
  exact hω.mono h

theorem IsProcess.stoppedValue (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hl : D.Local) (hτ : IsStoppingTime ξ.F τ) (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    D.Integral (stopAt τ H) (MeasureTheory.stoppedValue X τ) := by
  have hu := hx.stopped hd hl hτ hr
  have he : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, τ ω ≤ ((n:ℝ≥0) : WithTop ℝ≥0) := by
    filter_upwards [hf] with ω hω
    obtain ⟨n,hn⟩ := cover_finite_time hω
    filter_upwards [eventually_ge_atTop n] with j hj
    exact hn.trans (WithTop.coe_le_coe.mpr (by exact_mod_cast hj))
  obtain ⟨I,hi,h⟩ := of_eventually_equal hd hl hu.predictable
    (fun n : ℕ => hu.integral n) (he.mono fun _ h => h.mono fun _ hn y =>
      (upTo_stopAt_of_le hn _ y).symm)
  refine ⟨hi.1,hi.2.congr ?_⟩
  filter_upwards [he,h] with ω hω hw
  obtain ⟨n,hn,he⟩ := (hω.and hw).exists
  exact he.trans (stoppedProcess_eq_of_ge hn)

theorem Regular.laws (h : D.Regular) : ξ.IntegralLaws D.Integral :=
  integral_laws h.continuous h.local_test

end SimpleRule
end LevyIntegration.Noise
