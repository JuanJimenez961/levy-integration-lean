module

public import LevyIntegration.Kernel.Mean

@[expose] public section

/-! # Exact criterion with no uniform bounds on the coefficient kernel -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}

namespace KernelModel

variable {B : ξ.KernelModel}

/-- Admissible simple tests, allowing parts of a finite-volume window to
have arbitrarily large rate. -/
def Test (B : ξ.KernelModel) (S : Field d Ω) := ξ.SimpleField S ∧ B.Admissible S

def DaniellIntegrable (B : ξ.KernelModel) (H : Field d Ω) : Prop :=
  ∃ S : ℕ → Field d Ω, (∀ n, B.Test (S n)) ∧
    Tendsto (fun n => B.mean (H-S n)) atTop (𝓝 0)

def Extension (B : ξ.KernelModel) (H : Field d Ω) (I : Ω → ℝ) : Prop :=
  ∃ (S : ℕ → Field d Ω) (Z : ℕ → Ω → ℝ), (∀ n, ξ.SimpleField (S n)) ∧
    (∀ n, B.IsIntegral (S n) (Z n)) ∧ Tendsto (fun n => B.mean (H-S n)) atTop (𝓝 0) ∧
    TendstoInMeasure P Z atTop I

theorem Extension.integrable (hi : B.Extension H I) : B.DaniellIntegrable H := by
  obtain ⟨S,Z,hs,hz,hm,_⟩ := hi
  exact ⟨S,fun n => ⟨hs n,(hz n).admissible⟩,hm⟩

theorem IsIntegral.full_extension (hi : B.IsIntegral H I) : B.Extension H I := by
  obtain ⟨S,Z,hs,hz,_,hm,ht⟩ := hi.simple_limit
  exact ⟨S,Z,hs,hz,(B.mean_iff_cap fun n => hi.predictable.sub (hs n).1).mpr hm,ht⟩

theorem closed (B : ξ.KernelModel) (hp : ξ.Predictable H) {F : ℕ → Field d Ω}
    (hf : ∀ n, ξ.Predictable (F n)) (ha : ∀ n, B.Admissible (F n))
    (ht : Tendsto (fun n => B.mean (H-F n)) atTop (𝓝 0)) : B.Admissible H := by
  refine (B.normalized_criterion hp).mp (B.normalized_regular.continuous.closed
    (hp.div B.normalizer_pred) (fun n => (hf n).div B.normalizer_pred)
    (fun n => (B.normalized_criterion (hf n)).mpr (ha n)) ?_)
  have he (n) : H / B.normalizer - F n / B.normalizer = (H-F n) / B.normalizer :=
    funext fun _ => (sub_div _ _ _).symm
  simp only [he,normalized_mean]
  exact ht

theorem full_integrable_iff (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    B.DaniellIntegrable H ↔ B.Admissible H := by
  constructor
  · rintro ⟨S,hs,ht⟩
    exact B.closed hp (fun n => (hs n).1.1) (fun n => (hs n).2) ht
  intro ha
  obtain ⟨I,hi⟩ := B.exists_integral hp ha
  exact hi.full_extension.integrable

theorem full_extension_iff (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    B.Extension H I ↔ B.IsIntegral H I := by
  refine ⟨fun h => ?_,IsIntegral.full_extension⟩
  obtain ⟨J,hj⟩ := B.exists_integral hp ((B.full_integrable_iff hp).mp h.integrable)
  obtain ⟨S,Z,hs,hz,hm,ht⟩ := h
  have hl := hj.tendsto_of_cap hz ((B.mean_iff_cap (fun n => hp.sub (hs n).1)).mp hm)
  exact hj.congr (tendstoInMeasure_ae_unique hl ht)

theorem full_daniell_criterion (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    (∃ I, B.Extension H I) ↔ B.Admissible H :=
  ⟨fun ⟨_,hi⟩ => (B.full_integrable_iff hp).mp hi.integrable,fun ha => by
    obtain ⟨I,hi⟩ := B.exists_integral hp ha
    exact ⟨I,hi.full_extension⟩⟩

theorem full_associativity (B : ξ.KernelModel) (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    (B.weighted hp).Extension G I ↔ B.Extension (G*H) I := by
  rw [full_extension_iff _ hg,full_extension_iff _ (hg.mul hp),weighted_integral _ _ hg]

end KernelModel
end LevyIntegration.Noise
