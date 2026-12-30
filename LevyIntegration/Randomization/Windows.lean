module

public import LevyIntegration.Randomization.Deterministic

@[expose] public section

/-! # Deterministic finite-dimensional laws and finite-control windows -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace LocalTriplet

variable {d : ℕ} (C : LocalTriplet (ST d))

variable {ι : Type*} {F : ι → ST d → ℝ} {U : ι → driver.Samples d → ℝ}

theorem integrated_charFun_pi [Fintype ι]
    (h : ∀ i, C.model.IsIntegral (deterministic (F i)) (U i)) (hm : ∀ i, Measurable (F i))
    (a : EuclideanSpace ℝ ι) :
    charFun ((driver.probabilityMeasure d).map (fun ω => WithLp.toLp 2 (U · ω))) a =
      Complex.exp (∫ y, C.exponent y (∑ i, a i * F i y) ∂base d) := by
  rw [LevyKernel.integrated_charFun_pi (L := C.kernel) (W := white d) h hm]
  exact congrArg Complex.exp (integral_congr_ae (ae_of_all _ fun y => C.kernel_exponent y _))

theorem independently_scattered
    (h : ∀ i, C.model.IsIntegral (deterministic (F i)) (U i)) (hm : ∀ i, Measurable (F i))
    (hd : ∀ i j, i ≠ j → ∀ᵐ y ∂base d, F i y = 0 ∨ F j y = 0) :
    iIndepFun U (driver.probabilityMeasure d) :=
  LevyKernel.independently_scattered (L := C.kernel) (W := white d) h hm hd

abbrev control := C.kernel.control
abbrev Window := C.kernel.Window

theorem control_eq :
    C.control = (base d).withDensity (fun y => C.rate y 1) := by
  unfold control LevyKernel.control
  exact congrArg (base d).withDensity (funext fun y => C.kernel_rate y 1)

def value (D : C.Window) := LevyKernel.value C.kernel (white d) D

theorem integral (D : C.Window) :
    C.model.IsIntegral (deterministic (D.val.indicator 1)) (C.value D) :=
  LevyKernel.integral C.kernel (white d) D

theorem levy_khintchine (D : C.Window) (u : ℝ) :
    charFun ((driver.probabilityMeasure d).map (C.value D)) u =
      Complex.exp (∫ y in D.val, C.exponent y u ∂base d) := by
  rw [value,LevyKernel.levy_khintchine]
  exact congrArg Complex.exp (integral_congr_ae (ae_of_all _ fun y => C.kernel_exponent y _))

theorem value_independent {A : ι → C.Window}
    (hd : Pairwise fun i j => Disjoint (A i).val (A j).val) :
    iIndepFun (fun i => C.value (A i)) (driver.probabilityMeasure d) :=
  LevyKernel.value_independent C.kernel (white d) hd

theorem countably_additive_ae {A : ℕ → C.Window} {D : C.Window}
    (hd : Pairwise fun i j => Disjoint (A i).val (A j).val) (he : D.val = ⋃ i, (A i).val) :
    ∀ᵐ ω ∂driver.probabilityMeasure d, Tendsto (fun n => ∑ i ∈ Finset.range n, C.value (A i) ω)
      atTop (𝓝 (C.value D ω)) :=
  LevyKernel.countably_additive_ae C.kernel (white d) hd he

end LocalTriplet
end LevyIntegration
