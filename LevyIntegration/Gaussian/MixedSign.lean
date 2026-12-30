module

public import LevyIntegration.Gaussian.CellBound
import all LevyIntegration.Gaussian.CellBound
import all LevyIntegration.Gaussian.CellSign
import all LevyIntegration.SignMean

@[expose] public section

/-! # Cell estimates for the mixed Daniell mean

The signs must be the same for both components. A separate passage to
the limit allows a vanishing error in the capped Gaussian cell estimate.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H : Field d Ω} {D : Set (ST d)}

/-- The mixed mean controls the sum of the squared mixed increments. -/
theorem mixed_cell_mean_le {n : ℕ} (σ : ℝ) (C : CellPartition D n)
    (hs : ξ.SimpleField H) (X Y : Fin n → Ω → ℝ)
    (hx : ∀ i, ξ.IsIntegral ((Prod.fst ⁻¹' C.cell i).indicator H) (X i))
    (hy : ∀ i, W.Integral ((Prod.fst ⁻¹' C.cell i).indicator H) (Y i)) :
    (∫⁻ ω, min 1 (∑ i, ‖X i ω + σ * Y i ω‖ₑ ^ (2:ℕ)) ∂P) ≤
      100 * (W.mixedRule σ).mean H := by
  apply sign_cap_bound (fun i ω => X i ω + σ * Y i ω)
  intro s
  let c := fun i => if s i then (1:ℝ) else -1
  let U := fun i => (Prod.fst ⁻¹' C.cell i).indicator H
  have hu (i : Fin n) (_ : i ∈ Finset.univ) : ξ.SimpleField (U i) := hs.cell (C.meas i)
  have hf := ξ.simpleField_finsetSum Finset.univ (fun i hi => (hu i hi).smul (c i))
  have hi := ξ.isIntegral_weighted_sum ξ.simple_exists ξ.simple_continuity
    Finset.univ c hu (fun i _ => hx i)
  have hg := Integral.finset_sum Finset.univ (fun i => (hy i).smul (c i))
  have hm : (W.mixedRule σ).value (∑ i, c i • U i)
      (fun ω => ∑ i, if s i then X i ω + σ * Y i ω else -(X i ω + σ * Y i ω)) := by
    refine ⟨_,_,hi,hg,ae_of_all _ fun ω => ?_⟩
    dsimp only
    rw [Finset.sum_apply,Finset.sum_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  refine ⟨aemeasurable_const.min ((W.mixedRule σ).measurable hf hm).eNorm,?_⟩
  exact le_iSup_of_le _ (le_iSup_of_le hf (le_iSup_of_le (signed_field_dom C s)
    (le_iSup_of_le _ (le_iSup_of_le hm le_rfl))))

/-- Recover the capped energy from a uniform estimate on a sequence of
fine partitions with vanishing additive error. The given Gaussian values
may be arbitrary almost-everywhere representatives. -/
theorem pathEnergy_le_of_cells {n : ℕ → ℕ} (C : ∀ j, CellPartition D (n j))
    (hf : base d D ≠ ∞) (hd : MeasurableSet D)
    (hc : ∀ j i, base d ((C j).cell i) ≤ ((j:ℝ≥0∞) + 1)⁻¹)
    (hs : ξ.SimpleField H) (hD : ∀ z : ST d × Ω, z.1 ∉ D → H z = 0)
    {Y : ∀ j, Fin (n j) → Ω → ℝ}
    (hy : ∀ j i, W.Integral ((Prod.fst ⁻¹' (C j).cell i).indicator H) (Y j i))
    {K : ℝ≥0∞} {e : ℕ → ℝ≥0∞}
    (hb : ∀ j, (∫⁻ ω, min 1 (∑ i, ‖Y j i ω‖ₑ ^ (2:ℕ)) ∂P) ≤ K + e j)
    (he : Tendsto e atTop (𝓝 0)) :
    (∫⁻ ω, min 1 (pathEnergy H ω) ∂P) ≤ K := by
  choose X hm hx using fun j i => measurable_cell_value W (hs.cell ((C j).meas i))
  refine cap_bound_of_limit hs C hx hm ?_ he (fun _ ha => cell_limit C hf hd hc hs hD hx ha)
  intro j
  refine le_trans (lintegral_congr_ae ?_).le (hb j)
  filter_upwards [ae_all_iff.mpr fun i => (hx j i).unique (hy j i)] with ω hω
  simp only [hω]

end LevyIntegration.Noise.GaussianWhite
