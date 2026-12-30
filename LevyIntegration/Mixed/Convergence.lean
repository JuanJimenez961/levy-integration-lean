module

public import LevyIntegration.Mixed.Integral
import all LevyIntegration.Algebra.Integral
import all LevyIntegration.Gaussian.Mixed

@[expose] public section

/-! # Convergence in the mixed Daniell mean and countable additivity -/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.MixedBasis

open GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {B : ξ.MixedBasis} {H G : Field d Ω} {I J : Ω → ℝ}

theorem Admissible.mono (ha : B.Admissible H) (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (hb : ∀ z, |G z| ≤ |H z|) : B.Admissible G := by
  obtain ⟨hj,he⟩ := (B.admissible_iff hp).mp ha
  refine (B.admissible_iff hg).mpr ⟨ξ.admissible_mono hj hb,?_⟩
  filter_upwards [he] with ω hω
  refine ne_top_of_le_ne_top hω (pathEnergy_mono (fun z => ?_) ω)
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)

theorem of_simple (hs : ξ.SimpleField H) (hi : B.rule.value H I) : B.IsIntegral H I := by
  obtain ⟨U,V,hu,hv,he⟩ := hi
  exact (of_components (B := B) hs.1 hu (hv.localIntegral.smul B.σ)).congr he.symm

theorem IsIntegral.tendsto_of_dominated {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}
    (hi : B.IsIntegral H I) (hk : ∀ n, B.IsIntegral (F n) (K n))
    (hg : ξ.Predictable G) (ha : B.Admissible G)
    (hb : ∀ n z, |H z - F n z| ≤ |G z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (H z))) :
    TendstoInMeasure P K atTop I := by
  obtain ⟨hj,he⟩ := (B.admissible_iff hg).mp ha
  obtain ⟨X,Y,hx,hy,rfl⟩ := hi.components
  choose U V hu hv eq using fun n => (hk n).components
  have hl := hx.tendsto_of_dominated hi.predictable hg hj
    (fun n => (hk n).predictable) hu hb ht
  have hl' := hy.tendsto_of_dominated hv (hg.smul B.σ) he (fun n z => by
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb n z) (abs_nonneg _))
    (fun z => (ht z).const_mul _)
  rw [show K = fun n => U n + V n from funext eq]
  simpa only [one_mul,Pi.add_def] using probability_sum 1 hl hl'

theorem IsIntegral.mean_bound (hi : B.IsIntegral H I) :
    (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) ≤ B.rule.mean H := by
  let _ := ξ.isProbability
  obtain ⟨S,hS,hb,he,ht⟩ := ξ.simple_dominated hi.predictable
  choose X hx using fun j => B.rule.exists_value _ (hS j)
  have hl := hi.tendsto_of_dominated (fun j => of_simple (hS j) (hx j))
    hi.predictable hi.admissible he ht
  obtain ⟨φ,_,hφ⟩ := hl.exists_seq_tendsto_ae
  let K := fun j ω => min 1 ‖X (φ j) ω‖ₑ
  have hK : ∀ j, AEMeasurable (K j) P := fun j => aemeasurable_const.min
    (B.rule.measurable (hS _) (hx _)).eNorm
  calc
    _ = ∫⁻ ω, liminf (fun j => K j ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hφ] with ω hω
      exact ((tendsto_const_nhds (x := (1:ℝ≥0∞))).min hω.eNorm).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ ω, K j ω ∂P) atTop := lintegral_liminf_le' hK
    _ ≤ B.rule.mean H := by
      refine liminf_le_of_frequently_le (Frequently.of_forall fun j => ?_)
      exact le_iSup_of_le (S (φ j)) (le_iSup_of_le (hS (φ j)) (le_iSup_of_le (hb (φ j))
        (le_iSup_of_le (X (φ j)) (le_iSup_of_le (hx (φ j)) le_rfl))))

theorem IsIntegral.tendsto_of_mean {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}
    (hi : B.IsIntegral H I) (hk : ∀ n, B.IsIntegral (F n) (K n))
    (hm : Tendsto (fun n => B.rule.mean (H-F n)) atTop (𝓝 0)) :
    TendstoInMeasure P K atTop I := by
  have hl := in_measure_of_mean (fun n => (hi.sub (hk n)).aemeasurable)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun _ => bot_le)
      (fun n => (hi.sub (hk n)).mean_bound))
  rw [tendstoInMeasure_iff_norm] at hl ⊢
  intro ε hε
  simpa only [Pi.sub_apply,sub_zero,norm_sub_rev (I _) (K _ _)] using hl ε hε

theorem dominated_mean (B : ξ.MixedBasis) {F : ℕ → Field d Ω}
    (hp : ξ.Predictable H) (ha : B.Admissible H) (hf : ∀ n, ξ.Predictable (F n))
    (hb : ∀ n z, |F n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0)) :
    Tendsto (fun n => B.rule.mean (F n)) atTop (𝓝 0) := by
  have hj := dominated_mean_limit hp ((B.admissible_iff hp).mp ha).1 hb ht
  by_cases he : B.σ = 0
  · simpa only [rule,he,mixed_zero_mean] using hj
  obtain ⟨I,hi⟩ := B.exists_integral hp ha
  have hg := (B.white.mixed_components he hp hi.extension.integrable).2
  have hl := B.white.local_mean_limit hp hg hf hb ht
  have hc : 1 + ‖B.σ‖ₑ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,eNorm_ne_top⟩
  have hv := hj.add (ENNReal.Tendsto.const_mul hl (.inr hc))
  rw [mul_zero,add_zero] at hv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv (fun _ => bot_le)
    (fun _ => B.white.mixed_mean_le B.σ _)

/-- Full local Gaussian energy suffices. The summands and union use
Daniell extensions and may have infinite second moments. -/
theorem IsIntegral.countably_additive {A : ℕ → Set (ST d × Ω)} {K : ℕ → Ω → ℝ}
    (hd : Pairwise (Function.onFun Disjoint A))
    (hi : B.IsIntegral ((⋃ j, A j).indicator H) I)
    (hk : ∀ j, B.IsIntegral ((A j).indicator H) (K j)) :
    TendstoInMeasure P (fun n => ∑ j ∈ Finset.range n, K j) atTop I :=
  hi.tendsto_of_dominated (fun n => IsIntegral.finset_sum (Finset.range n) hk)
    hi.predictable hi.admissible (fun n z => (partial_indicators A H hd z).1 n)
    (fun z => (partial_indicators A H hd z).2)

end LevyIntegration.Noise.MixedBasis
