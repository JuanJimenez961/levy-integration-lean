module

public import LevyIntegration.Gaussian.Daniell
public import LevyIntegration.Process.Uniform

@[expose] public section

/-!
# Existence of the Daniell extension for any simple integral rule

No explicit form of the random variables or continuity of the rule is required.
The difference estimate for two approximations makes the simple values Cauchy
in probability. The almost sure extraction is applied to constant processes.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.SimpleRule

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω} {D : ξ.SimpleRule}

theorem DaniellIntegrable.exists_extension (hi : D.DaniellIntegrable H)
    (hp : ξ.Predictable H) : ∃ I, D.Extension H I := by
  let _ := ξ.isProbability
  obtain ⟨S,hs,ht⟩ := hi
  choose K hk using fun n => D.exists_value _ (hs n)
  have hc (n : ℕ) (ε : ℝ) (he : 0 < ε) :
      Tendsto (fun ij : ℕ × ℕ => P {ω | ∃ t : ℝ≥0, t < n ∧ ε < |K ij.1 ω - K ij.2 ω|})
        atTop (𝓝 0) := by
    apply Filter.tendsto_of_seq_tendsto
    intro f hf
    have h1 : Tendsto (fun i => (f i).1) atTop atTop :=
      tendsto_fst.comp (by rwa [← prod_atTop_atTop_eq] at hf)
    have h2 : Tendsto (fun i => (f i).2) atTop atTop :=
      tendsto_snd.comp (by rwa [← prod_atTop_atTop_eq] at hf)
    have h := D.test_difference hp (fun i => hs (f i).1) (fun i => hk (f i).1) (ht.comp h1)
      (fun i => hs (f i).2) (fun i => hk (f i).2) (ht.comp h2)
    rw [tendstoInMeasure_iff_norm] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε he)
      (fun _ => bot_le) (fun i => measure_mono ?_)
    rintro ω ⟨_,_,hω⟩
    simpa only [mem_ofPred_eq,sub_zero,Real.norm_eq_abs] using hω.le
  obtain ⟨k,hk',Y,hy⟩ := exists_uniform_subseq (fun i _ => K i) hc
  refine ⟨Y 0,S ∘ k,K ∘ k,fun i => hs (k i),fun i => hk (k i),
    ht.comp hk'.tendsto_atTop,tendstoInMeasure_of_tendsto_ae (fun i =>
      (D.measurable (hs (k i)) (hk (k i))).aestronglyMeasurable) ?_⟩
  filter_upwards [hy] with ω hω
  exact (hω 1).tendsto_at (by simp)

theorem daniell_integrable_iff (D : ξ.SimpleRule) (hp : ξ.Predictable H) :
    D.DaniellIntegrable H ↔ ∃ I, D.Extension H I :=
  ⟨fun h => h.exists_extension hp,fun ⟨_,hi⟩ => hi.integrable⟩

end LevyIntegration.Noise.SimpleRule
