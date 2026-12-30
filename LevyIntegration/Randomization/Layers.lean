module

public import LevyIntegration.Randomization.Splitting

@[expose] public section

/-! # Decomposing a measurable family of Lévy measures into probability kernels -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

/-- A real Lévy measure at each parameter. The kernel need not come with
a dominating measure, a sampler or a uniform bound on truncated moments. -/
structure JumpKernel (α : Type*) [MeasurableSpace α] where
  measure : Kernel α ℝ
  noZero : ∀ x, measure x {0} = 0
  levy : ∀ x, (∫⁻ z, cutSquare z ∂measure x) ≠ ∞

namespace JumpKernel

variable (J : JumpKernel α)

def level (n : ℕ) := {z | ((n:ℝ≥0∞)+1)⁻¹ ≤ cutSquare z}

theorem level_measurable (n : ℕ) : MeasurableSet (level n) :=
  measurableSet_le measurable_const cutSquare_meas

theorem levels_cover : ⋃ n, level n = ({0} : Set ℝ)ᶜ := by
  ext z
  rw [mem_iUnion,mem_compl_iff,mem_singleton_iff]
  constructor
  · rintro ⟨n,hn⟩ rfl
    have h1 : ((n:ℝ≥0∞)+1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by finiteness)
    exact h1 (nonpos_iff_eq_zero.mp (le_trans hn (cutSquare_zero.le)))
  intro hz
  have hp : 0 < cutSquare z :=
    ENNReal.rpow_pos_of_nonneg (lt_min one_pos (eNorm_pos.mpr hz)) (by norm_num)
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hp.ne'
  exact ⟨n,le_trans (ENNReal.inv_le_inv.mpr le_self_add) hn.le⟩

def layer (n : ℕ) := J.measure.restrict (MeasurableSet.disjointed level_measurable n)

theorem layer_finite (n : ℕ) (x : α) : J.layer n x univ ≠ ∞ := by
  rw [layer,Kernel.restrict_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have h1 : ((n:ℝ≥0∞)+1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by finiteness)
  have h2 : ((n:ℝ≥0∞)+1)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by positivity)
  exact ne_top_of_le_ne_top (ENNReal.div_ne_top (J.levy x) h1)
    ((measure_mono (disjointed_le level n)).trans
      (meas_ge_le_lintegral_div cutSquare_meas.aemeasurable h1 h2))

theorem sum_layers (x : α) (hs : MeasurableSet s) (hz : 0 ∉ s) :
    ∑' n, J.layer n x s = J.measure x s := by
  simp_rw [layer,Kernel.restrict_apply,Measure.restrict_apply hs]
  rw [← measure_iUnion
      (f := fun n => s ∩ disjointed level n)
      (fun i j hij => (disjoint_disjointed level hij).mono inter_subset_right inter_subset_right)
      (fun i => hs.inter (MeasurableSet.disjointed level_measurable i)),
    ← inter_iUnion,iUnion_disjointed,levels_cover]
  exact congrArg _ (inter_eq_self_of_subset_left fun _ h he => hz (mem_singleton_iff.mp he ▸ h))

def unitBlock (n : ℕ) : Kernel α ℝ :=
  block (J.layer (Nat.unpair n).1) (Nat.unpair n).2

instance (n : ℕ) : IsMarkovKernel (J.unitBlock n) :=
  block_markov _ (J.layer_finite _) _

theorem sum_blocks (x : α) (hs : MeasurableSet s) (hz : 0 ∉ s) :
    ∑' n, J.unitBlock n x s = J.measure x s := by
  rw [← Nat.pairEquiv.tsum_eq (fun n => J.unitBlock n x s)]
  have h (ij : ℕ × ℕ) : J.unitBlock (Nat.pairEquiv ij) x s =
      block (J.layer ij.1) ij.2 x s := by
    rw [unitBlock,show Nat.unpair (Nat.pairEquiv ij) = ij from Nat.pairEquiv.symm_apply_apply ij]
  simp_rw [h]
  rw [tsum_prod (f := fun i j => block (J.layer i) j x s)]
  simp_rw [fun i => block_sum (J.layer i) x hz]
  exact J.sum_layers x hs hz

instance sFinite : IsSFiniteKernel J.measure := by
  let u := ({0} : Set ℝ)ᶜ
  have hu : MeasurableSet u := (measurableSet_singleton _).compl
  refine ⟨fun n => (J.unitBlock n).restrict hu,fun n => inferInstance,?_⟩
  refine Kernel.ext fun x => Measure.ext fun s hs => ?_
  rw [Kernel.sum_apply' _ x hs]
  simp_rw [Kernel.restrict_apply,Measure.restrict_apply hs]
  rw [J.sum_blocks x (hs.inter hu) (fun h => h.2 rfl)]
  exact (measure_sdiff_null (J.noZero x)).symm

instance sigmaFinite (x : α) : SigmaFinite (J.measure x) :=
  Source.sigmaFinite_of_jumpMoment (J.noZero x) (J.levy x)

end JumpKernel
end LevyIntegration
