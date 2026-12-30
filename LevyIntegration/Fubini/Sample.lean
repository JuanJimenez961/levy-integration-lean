module

public import LevyIntegration.Fubini.Difference
import all LevyIntegration.JumpTimes
import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

/-! # Joint representatives for uncompensated Poisson sums

The input random measure only has almost surely finite mass on each
finite-intensity window. We make no pointwise finiteness assumption
on samples in the exceptional set.
-/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

open ProbabilityTheory

private def clipped (ξ : Noise d P) (α : Type*) [MeasurableSpace α] (n k : ℕ) :
    Kernel (α × Ω) (Mark d) :=
  let K : Kernel (α × Ω) (Mark d) := ⟨fun p => ξ.N p.2,ξ.measurable.comp measurable_snd⟩
  let hs := measurableSet_spanningSets ξ.intensity n
  Kernel.piecewise (measurableSet_lt (K.measurable_coe hs) (measurable_const (a := (k:ℝ≥0∞))))
    (K.restrict hs) 0

private theorem clipped_eq (ξ : Noise d P) (p : α × Ω) (n k : ℕ) :
    clipped ξ α n k p = if ξ.N p.2 (spanningSets ξ.intensity n) < k then
      (ξ.N p.2).restrict (spanningSets ξ.intensity n) else 0 := by
  simp only [clipped,Kernel.piecewise_apply,Kernel.restrict_apply,zero_apply,mem_ofPred_eq]
  rfl

private instance (ξ : Noise d P) (n k : ℕ) : IsFiniteKernel (clipped ξ α n k) := by
  refine ⟨k,ENNReal.natCast_lt_top k,fun p => ?_⟩
  rw [clipped_eq]
  split
  · simpa using (by assumption : ξ.N p.2 (spanningSets ξ.intensity n) < k).le
  · simp

theorem joint_sample_nonneg (ξ : Noise d P) {f : (α × Ω) × Mark d → ℝ≥0∞}
    (hf : Measurable f) :
    ∃ g : α × Ω → ℝ≥0∞, Measurable g ∧
      ∀ᵐ ω ∂P, ∀ a, g (a,ω) = ∫⁻ z, f ((a,ω),z) ∂ξ.N ω := by
  let S := spanningSets ξ.intensity
  refine ⟨fun p => ⨆ n, ⨆ k, ∫⁻ z, f (p,z) ∂clipped ξ α n k p,
    Measurable.iSup (fun n => Measurable.iSup (fun k =>
      hf.lintegral_kernel_prod_right' (κ := clipped ξ α n k))),?_⟩
  filter_upwards [ξ.ae_finite_windows] with ω hω
  intro a
  have he := setLIntegral_iUnion_of_directed (μ := ξ.N ω) (fun z => f ((a,ω),z))
    (show Monotone S from fun _ _ h => spanningSets_mono h).directed_le
  rw [show (⋃ n, S n) = univ from iUnion_spanningSets _,Measure.restrict_univ] at he
  rw [he]
  refine iSup_congr fun n => le_antisymm (iSup_le fun k => ?_) ?_
  · rw [clipped_eq]
    split
    · exact le_rfl
    · simp
  · obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (hω n)
    refine le_iSup_of_le k ?_
    rw [clipped_eq,ite_eq_left hk]

/-- A jointly measurable representative that works for every parameter
outside a single null set in the sample variable, wherever the path
integral exists. -/
theorem JointMarked.sample (hp : ξ.JointMarked R) :
    ∃ I : α → Ω → ℝ, Measurable (uncurry I) ∧
      ∀ᵐ ω ∂P, ∀ a, Integrable (R a ω) (ξ.N ω) →
        I a ω = ∫ z, R a ω z ∂ξ.N ω := by
  let f := fun p : (α × Ω) × Mark d => R p.1.1 p.1.2 p.2
  have hm : Measurable f := hp.measurable.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  obtain ⟨X,hX,hx⟩ := ξ.joint_sample_nonneg hm.ennreal_ofReal
  obtain ⟨Y,hY,hy⟩ := ξ.joint_sample_nonneg hm.neg.ennreal_ofReal
  refine ⟨fun a ω => (X (a,ω)).toReal - (Y (a,ω)).toReal,
    hX.ennreal_toReal.sub hY.ennreal_toReal,?_⟩
  filter_upwards [hx,hy] with ω h₁ h₂
  intro a ha
  rw [h₁ a,h₂ a]
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part ha).symm

end LevyIntegration.Noise
