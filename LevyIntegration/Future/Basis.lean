module

public import LevyIntegration.Future.Joint
public import LevyIntegration.Mixed.Law

@[expose] public section

/-! # The mixed Lévy basis directly from the two marginal source laws

Both source laws refer to the same filtration. Continuous Gaussian sample
paths and simplicity of the Poisson times force joint independence. This
constructor leaves the original explicit-coupling API available.
-/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {s t l r : ℝ≥0} {D : Set (Mark d)} {A : Set Ω}

namespace GaussianWhite
variable {W : ξ.GaussianWhite} {f : ST d → ℝ} {Y : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

variable {ι : Type*} [Fintype ι] {F : ι → ST d → ℝ} {G : ι → Ω → ℝ}

theorem joint_future_map {α : Type*} [MeasurableSpace α] {Z : Ω → α}
    (hg : ∀ i, W.Integral (deterministic (F i)) (G i)) (hf : ∀ i, Measurable (F i))
    (hs : ∀ i y, 0 < y.1 → y.1 ≤ (s:ℝ) → F i y = 0)
    (hz : Measurable[ξ.futurePoints s] Z) (hA : MeasurableSet[ξ.F s] A) :
    (P.restrict A).map (fun ω => (Z ω,fun i => G i ω)) =
      P A • P.map (fun ω => (Z ω,fun i => G i ω)) := by
  let _ := ξ.isProbability
  have hm := hz.mono (ξ.futurePoints_le s) le_rfl
  have h : AEMeasurable (fun ω => (Z ω,fun i => G i ω)) P :=
    hm.aemeasurable.prodMk (AEMeasurable.of_eval fun i =>
      (hg i).memLp.aestronglyMeasurable.aemeasurable)
  apply Measure.ext_prod
  intro E S hE hS
  have he := joint_future hg hf hs hA (hz hE) hS
  have he' := joint_future hg hf hs MeasurableSet.univ (hz hE) hS
  rw [measure_univ,one_mul,univ_inter] at he'
  rw [smul_apply,smul_eq_mul,Measure.map_apply_of_aemeasurable h.restrict (hE.prod hS),
    Measure.map_apply_of_aemeasurable h (hE.prod hS),
    Measure.restrict_apply' (ξ.F.le _ _ hA)]
  change P ((Z ⁻¹' E ∩ (fun ω i => G i ω) ⁻¹' S) ∩ A) =
    P A * P (Z ⁻¹' E ∩ (fun ω i => G i ω) ⁻¹' S)
  rw [inter_comm _ A,← inter_assoc,he,he',mul_assoc]

theorem future_sum_vector {J Z : ι → Ω → ℝ}
    (hz : ∀ i, W.Integral (deterministic (F i)) (Z i)) (hf : ∀ i, Measurable (F i))
    (hs : ∀ i y, 0 < y.1 → y.1 ≤ (s:ℝ) → F i y = 0)
    (hm : ∀ i, Measurable[ξ.futurePoints s] (J i)) (he : ∀ i, G i = J i + Z i)
    (hA : MeasurableSet[ξ.F s] A) {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    P (A ∩ (fun ω i => G i ω) ⁻¹' S) = P A * P ((fun ω i => G i ω) ⁻¹' S) := by
  have hm' : Measurable[ξ.futurePoints s] (fun ω i => J i ω) := by
    let : MeasurableSpace Ω := ξ.futurePoints s
    exact Measurable.of_eval hm
  have hp := joint_future_map hz hf hs hm' hA
  let U := fun ω => (fun i => J i ω,fun i => Z i ω)
  let R := (fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2) ⁻¹' S
  have hR : MeasurableSet R := (measurable_fst.add measurable_snd) hS
  have hu : AEMeasurable U P :=
    (hm'.mono (ξ.futurePoints_le s) le_rfl).aemeasurable.prodMk
      (AEMeasurable.of_eval fun i => (hz i).memLp.aestronglyMeasurable.aemeasurable)
  have hr : U ⁻¹' R = (fun ω i => G i ω) ⁻¹' S := by
    simp only [he]
    rfl
  have h := congrArg (fun μ : Measure ((ι → ℝ) × (ι → ℝ)) => μ R) hp
  change (P.restrict A).map U R = (P A • P.map U) R at h
  rw [Measure.map_apply_of_aemeasurable hu.restrict hR,
    Measure.restrict_apply' (ξ.F.le s _ hA),inter_comm,smul_apply,smul_eq_mul,
    Measure.map_apply_of_aemeasurable hu hR,hr] at h
  exact h

theorem independent_jump_vector {κ : Type*} {H : κ → ST d → ℝ} {J : κ → Ω → ℝ}
    (hg : ∀ i, W.Integral (deterministic (F i)) (G i)) (hf : ∀ i, Measurable (F i))
    (hj : ∀ i, ξ.IsIntegral (deterministic (H i)) (J i)) (hh : ∀ i, Measurable (H i)) :
    IndepFun (fun ω i => J i ω) (fun ω i => G i ω) P := by
  refine independent_future (s := 0) hg hf (fun _ _ h₁ h₂ => (h₁.not_ge h₂).elim) ?_
  have h (i) : Measurable[ξ.futurePoints 0] (J i) :=
    (hj i).future_measurable (hh i) fun _ h₁ h₂ => (h₁.not_ge h₂).elim
  let : MeasurableSpace Ω := ξ.futurePoints 0
  exact Measurable.of_eval h

/-- A filtered Gaussian white noise over the given jump basis suffices. -/
def mixedBasis (W : ξ.GaussianWhite) (σ : ℝ) : ξ.MixedBasis where
  white := W
  σ := σ
  independent := by
    intro ι _ D J G hm _ hj hg
    exact independent_jump_vector hg (fun i => measurable_const.indicator (hm i))
      hj (fun i => measurable_const.indicator (hm i))

end GaussianWhite

/-- This variant of `Isonormal.toMixedBasis` derives the cross-family
independence from the shared filtration, including in nontrivial drift. -/
def Isonormal.mixedBasis (D : ξ.Isonormal) (σ : ℝ) : ξ.MixedBasis :=
  D.toGaussianWhite.mixedBasis σ

end LevyIntegration.Noise
