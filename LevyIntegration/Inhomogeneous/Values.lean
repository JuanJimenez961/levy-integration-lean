module

public import LevyIntegration.Inhomogeneous.Scattering
public import LevyIntegration.Inhomogeneous.Control
public import LevyIntegration.Kernel.Sets

@[expose] public section

/-! # Random measure values on all windows of finite control -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise Noise.GaussianWhite

variable {d : ℕ} {ν : Measure ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ} {f g : ST d → ℝ}

namespace LevyKernel

variable {L : LevyKernel d ξ.ν}

variable (L : LevyKernel d ξ.ν) (W : ξ.GaussianWhite)

theorem exists_value (D : L.Window) :
    ∃ I, (L.model W).IsIntegral (deterministic (D.val.indicator 1)) I := by
  obtain ⟨I,hi⟩ := (L.window_iff W D.property.1).mpr D.property.2
  exact ⟨I,((L.model W).full_extension_iff
    (ξ.deterministic_predictable (measurable_one.indicator D.property.1))).mp hi⟩

def value (D : L.Window) : Ω → ℝ := (L.exists_value W D).choose

theorem integral (D : L.Window) :
    (L.model W).IsIntegral (deterministic (D.val.indicator 1)) (L.value W D) :=
  (L.exists_value W D).choose_spec

theorem levy_khintchine (D : L.Window) (u : ℝ) :
    MeasureTheory.charFun (P.map (L.value W D)) u =
      Complex.exp (∫ y in D.val, L.exponent y u ∂base d) := by
  rw [integrated_charFun (L.integral W D) (measurable_one.indicator D.property.1),
    ← integral_indicator D.property.1]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ D.val <;> simp [h]

theorem value_independent {ι : Type*} {A : ι → L.Window}
    (hd : Pairwise fun i j => Disjoint (A i).val (A j).val) :
    iIndepFun (fun i => L.value W (A i)) P := by
  refine independently_scattered (fun i => L.integral W (A i))
    (fun i => measurable_one.indicator (A i).property.1) fun i j hij => ae_of_all _ fun y => ?_
  by_cases hy : y ∈ (A i).val
  · exact Or.inr (indicator_of_notMem (disjoint_left.mp (hd hij) hy) _)
  exact Or.inl (indicator_of_notMem hy _)

theorem countably_additive {A : ℕ → L.Window} {D : L.Window}
    (hd : Pairwise fun i j => Disjoint (A i).val (A j).val) (he : D.val = ⋃ i, (A i).val) :
    TendstoInMeasure P (fun n => ∑ i ∈ Finset.range n, L.value W (A i)) atTop (L.value W D) := by
  let E := fun i => (Prod.fst : ST d × Ω → ST d) ⁻¹' (A i).val
  have hh := L.integral W D
  have hu : deterministic (Ω := Ω) (D.val.indicator 1) = (⋃ i, E i).indicator 1 := by
    rw [he]
    dsimp only [E]
    rw [← preimage_iUnion]
    funext z
    by_cases hz : z.1 ∈ ⋃ i, (A i).val
    · exact (indicator_of_mem hz _).trans (indicator_of_mem (mem_preimage.mpr hz) (1 : Field d Ω)).symm
    exact (indicator_of_notMem hz _).trans (indicator_of_notMem (mt mem_preimage.mp hz) _).symm
  rw [hu] at hh
  exact hh.countably_additive (fun i => L.integral W (A i))
    (fun _ _ hij => Disjoint.preimage _ (hd hij))

end LevyKernel
end LevyIntegration
