module

public import LevyIntegration.DaniellCalculus.Exit

@[expose] public section

/-! # Uniqueness by first exit and Daniell dominated convergence -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

open Ito
variable {T : ℝ} {Z : ℝ≥0 → Ω → ℝ}

/-- An integrand vanishes when the left limit does. A random finite
multiplicative constant is allowed. -/
def LagBound (P : Measure Ω) (G H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ x : Space d,
    |G ((s,x),ω)| ≤ C * |leftEval X s.toNNReal ω| * |H ((s,x),ω)|

theorem LagBound.normalized (hb : LagBound P G H X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, let F (n : ℕ) := (n:ℝ) • upTo t (stopAt (firstExit X n) G)
      (∀ y, Tendsto (fun n => F n (y,ω)) atTop (𝓝 0)) ∧
      ∃ c : ℝ, ∀ n y, |F n (y,ω)| ≤ c * |upTo t H (y,ω)| := by
  filter_upwards [hb,hc] with ω hω hx
  obtain ⟨C,hC,hb⟩ := hω
  constructor
  · rintro ⟨s,x⟩
    by_cases hs : 0 < s
    · apply tendsto_const_nhds.congr'
      filter_upwards [firstExit_vanish hx.isRightContinuous (Real.toNNReal_pos.mpr hs)] with n hn
      by_cases he : (s.toNNReal : WithTop ℝ≥0) ≤ firstExit X n ω
      · have hzero : G ((s,x),ω) = 0 := by
          simpa only [hn he,abs_zero,mul_zero,zero_mul,abs_nonpos_iff] using hb s hs x
        simp [upTo,stopAt,indicator,hzero]
      simp only [upTo,stopAt,indicator,mem_ofPred_eq,Pi.smul_apply,smul_eq_mul]
      split
      · split
        · next h => exact (he h.2).elim
        simp
      simp
    simp [upTo,indicator,hs]
  · refine ⟨C,fun n y => ?_⟩
    obtain ⟨s,x⟩ := y
    simp only [Pi.smul_apply,smul_eq_mul,upTo,stopAt,indicator,mem_ofPred_eq]
    split
    · next ht =>
      split
      · next he =>
        rw [abs_mul,Nat.abs_cast]
        calc
          _ ≤ (n:ℝ) * (C * |leftEval X s.toNNReal ω| * |H ((s,x),ω)|) :=
            mul_le_mul_of_nonneg_left (hb s ht.1 x) (Nat.cast_nonneg _)
          _ = ((n:ℝ) * |leftEval X s.toNNReal ω|) * (C * |H ((s,x),ω)|) := by ring
          _ ≤ _ := mul_le_of_le_one_left (by positivity)
            (firstExit_upper hx (Real.toNNReal_pos.mpr he.1) he.2)
      simp only [mul_zero,abs_zero]
      positivity
    simp

/-- Pathwise uniqueness estimate. If X is the integral of G and
|G| ≤ C |X₋| |H| with H locally integrable, then X is indistinguishable
from zero. No integrability of the random constant C is required. -/
theorem IsProcess.zero_of_lag_bound (hx : D.IsProcess G X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hp : ξ.Predictable H) (hi : D.LocallyIntegrable H) (hb : LagBound P G H X) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = 0 := by
  have hu n := hx.stopped h.continuous h.local_test
    (firstExit_stopping (hx.adapted h.continuous h.adapted) n) hr
  have hz (t : ℝ≥0) : ∀ᵐ ω ∂P, ∀ s < t, X s ω = 0 := by
    let F (n : ℕ) := (n:ℝ) • upTo t (stopAt (firstExit X n) G)
    have hf n : ξ.Predictable (F n) := ((hu n).predictable.upTo t).smul _
    have hk n := ((hu n).value t).smul h.continuous ((hu n).predictable.upTo t) (n:ℝ)
    have hl := (hi t).path_limit h.continuous h.local_test (hp.upTo t) hf
      (hb.normalized (hx.cadlag h hr) t)
    have he := D.extension_zero.tendsto_of_mean h.continuous ξ.simpleField_zero.1 hf hk
      (by simpa only [sub_zero] using hl)
    obtain ⟨k,hk,hlim⟩ := he.exists_seq_tendsto_ae
    filter_upwards [hr,hlim] with ω hc hω
    exact fun _ hs => zero_of_stopped_limit hc hk.tendsto_atTop hω hs
  filter_upwards [ae_all_iff.mpr fun n : ℕ => hz n] with ω hω
  intro s
  obtain ⟨n,hn⟩ := exists_nat_gt s
  exact hω n s hn

end SimpleRule
end LevyIntegration.Noise
