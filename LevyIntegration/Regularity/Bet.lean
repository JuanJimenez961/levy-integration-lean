module

public import LevyIntegration.Regularity.Bounded
public import LevyIntegration.Calculus.Increments

@[expose] public section

/-! # Predictable trades on a single interval -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

variable {s t : ℝ≥0}

theorem IsProcess.trade (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hl : D.Local) (hst : s ≤ t) {E : Set Ω} (he : MeasurableSet[ξ.F s] E) :
    D.Integral (intervalWeight d s t (E.indicator 1) * H) (E.indicator (X t-X s)) := by
  have hp := (intervalWeight_predictable ((measurable_const (a := (1:ℝ))).indicator he)
    t).mul hx.predictable
  have hu := (hx.value t).sub (hx.value s) hd (hx.predictable.upTo t) (hx.predictable.upTo s)
  have hv := (hx.predictable.upTo t).sub (hx.predictable.upTo s)
  have hb : ∀ z, |(intervalWeight d s t (E.indicator 1) * H) z| ≤ |(upTo t H - upTo s H) z| := by
    intro z
    rw [intervalWeight_mul hst,abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    by_cases h : z.2 ∈ E <;> simp [h]
  obtain ⟨I,hi⟩ := (hu.integrable.mono hd hv hp hb).exists_extension hp
  have hm : MeasurableSet E := ξ.F.le s E he
  have heq := hi.locality hu hd hl hp hv hm (fun ω hω y => by
    rw [intervalWeight_mul hst]
    simp [hω])
  have hz := hi.locality D.extension_zero hd hl hp ξ.simpleField_zero.1 hm.compl
    (fun ω hω y => by
      rw [intervalWeight_mul hst]
      simp [show ω ∉ E from hω])
  refine ⟨hp,hi.congr ?_⟩
  filter_upwards [(ae_restrict_iff' hm).mp heq,(ae_restrict_iff' hm.compl).mp hz] with ω hf hg
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω]
    exact hf hω
  rw [indicator_of_notMem hω]
  exact hg hω

omit m in
theorem trade_bound (hst : s ≤ t) (E : Set Ω) (hb : ∀ z, |G z| ≤ |upTo s H z|) (z) :
    |(G + intervalWeight d s t (E.indicator 1) * H) z| ≤ |upTo t H z| := by
  have h := hb z
  rw [Pi.add_apply,intervalWeight_mul hst]
  by_cases hs : z.1.1 ≤ (s:ℝ)
  · have he : upTo t H z = upTo s H z := by
      have ht : z.1.1 ≤ (t:ℝ) := hs.trans (by exact_mod_cast hst)
      simp [upTo,indicator,hs,ht]
    simp only [Pi.sub_apply,he,sub_self,mul_zero,add_zero]
    exact h
  have he : upTo s H z = 0 := by simp [upTo,indicator,hs]
  rw [he,abs_zero,abs_nonpos_iff] at h
  rw [h,zero_add,Pi.sub_apply,he,sub_zero]
  by_cases hω : z.2 ∈ E <;> simp [hω]

end SimpleRule
end LevyIntegration.Noise
