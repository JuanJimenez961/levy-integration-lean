module

public import LevyIntegration.Gaussian.Complete
public import LevyIntegration.DominatedMean

@[expose] public section

/-! # Predictable splitting under pointwise domination -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

theorem Predictable.mul (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    ξ.Predictable (H*G) :=
  ⟨hp.measurable.mul hg.measurable,hp.predictable.mul hg.predictable⟩

theorem Predictable.div (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    ξ.Predictable (H/G) :=
  ⟨hp.measurable.div hg.measurable,hp.predictable.div hg.predictable⟩

theorem Predictable.abs (hp : ξ.Predictable H) : ξ.Predictable (fun z => |H z|) :=
  hp.comp (f := fun x => |x|) continuous_abs.measurable

theorem SimpleField.abs (hs : ξ.SimpleField S) : ξ.SimpleField (fun q => |S q|) := by
  obtain ⟨hp,hr,A,hm,hf,hz⟩ := hs
  refine ⟨hp.abs,(hr.image (fun x => |x|)).subset ?_,A,hm,hf,fun q hq => ?_⟩
  · rintro _ ⟨q,rfl⟩
    exact ⟨_,mem_range_self q,rfl⟩
  simp only [hz q hq,abs_zero]

namespace SimpleRule

/-- Clip a field to the interval bounded by the absolute value of a second field. -/
def clip (S H : Field d Ω) : Field d Ω :=
  fun z => max (-|H z|) (min (S z) |H z|)

theorem predictable_clip (hs : ξ.Predictable S) (hp : ξ.Predictable H) :
    ξ.Predictable (clip S H) := by
  have hm := hp.comp (f := fun x => |x|) continuous_abs.measurable
  exact ⟨hm.measurable.neg.max (hs.measurable.min hm.measurable),
    hm.predictable.neg.max (hs.predictable.min hm.predictable)⟩

omit m in
private theorem split_real (x y : ℝ) :
    |max (-|y|) (min x |y|)| ≤ |y| ∧ |max (-|y|) (min x |y|)| ≤ |x| ∧
    |x - max (-|y|) (min x |y|)| = max 0 (|x| - |y|) := by
  rcases le_total x (-|y|) with h|h
  · rw [max_eq_left (le_trans (min_le_left _ _) h),abs_neg,abs_abs,
      abs_of_nonpos (show x ≤ 0 by linarith [abs_nonneg y]),
      abs_of_nonpos (show x - -|y| ≤ 0 by linarith),max_eq_right (by linarith : 0 ≤ -x - |y|)]
    exact ⟨le_rfl,by linarith,by ring⟩
  rcases le_total x |y| with h'|h'
  · have hb := abs_le.mpr ⟨h,h'⟩
    rw [min_eq_left h',max_eq_right h,sub_self,abs_zero,max_eq_left (sub_nonpos.mpr hb)]
    exact ⟨hb,le_rfl,rfl⟩
  · rw [min_eq_right h',max_eq_right (by linarith [abs_nonneg y] : -|y| ≤ |y|),
      abs_abs,abs_of_nonneg ((abs_nonneg y).trans h'),abs_of_nonneg (sub_nonneg.mpr h'),
      max_eq_right (sub_nonneg.mpr h')]
    exact ⟨le_rfl,h',rfl⟩

omit m in
theorem clip_le (S H : Field d Ω) (z) :
    |clip S H z| ≤ |H z| ∧ |clip S H z| ≤ |S z| :=
  ⟨(split_real _ _).1,(split_real _ _).2.1⟩

omit m in
theorem residual_le (hb : ∀ z, |S z| ≤ |H z| + |G z|) (z) :
    |(S - clip S H) z| ≤ |G z| ∧ |(S - clip S H) z| ≤ |S z| := by
  rw [Pi.sub_apply,clip,(split_real _ _).2.2]
  exact ⟨max_le (abs_nonneg _) (by linarith [hb z]),
    max_le (abs_nonneg _) (sub_le_self _ (abs_nonneg _))⟩

omit m in
theorem clip_tendsto (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0)) (H : Field d Ω) (z) :
    Tendsto (fun n => clip (F n) H z) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := -|H z|)).max ((ht z).min (tendsto_const_nhds (x := |H z|)))
  rw [min_eq_left (abs_nonneg _),max_eq_right (neg_nonpos.mpr (abs_nonneg _))] at h
  exact h

end SimpleRule
end LevyIntegration.Noise
