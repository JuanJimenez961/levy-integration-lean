module

public import LevyIntegration.Color.Sign
import all LevyIntegration.Gaussian.CellLocal

@[expose] public section

/-! # Separating the continuous contribution by time partitions -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

variable {F : Field d Ω} {D : ξ.SimpleRule}

def capEnergy (G : Field d Ω) (P : Measure Ω) :=
  ∫⁻ ω, min 1 (pathEnergy G ω) ∂P

theorem PairProcess.cap_restricted (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ξ.SimpleField F) (hv : ∀ t, D.value (upTo t F) (X t)) (hT : 0 < T) :
    capEnergy (upTo T.toNNReal G) P ≤ 100 * D.mean F := by
  refine le_trans (lintegral_mono_ae ?_)
    (D.variation_bound hs hv hx.adapted hT (hx.gridVariation hr hT))
  filter_upwards [hx.finite.2 T.toNNReal] with ω hω
  apply min_le_min le_rfl
  have he : bracket G G T.toNNReal ω = (pathEnergy (upTo T.toNNReal G) ω).toReal :=
    diagonal_covariation (hx.gaussianField.upTo _) ω
  have hi : 0 ≤ ξ.jumpSquare H T.toNNReal ω := integral_nonneg fun _ => sq_nonneg _
  change _ ≤ ENNReal.ofReal (bracket G G T.toNNReal ω + ξ.jumpSquare H T.toNNReal ω)
  rw [he]
  exact le_trans (ENNReal.ofReal_toReal hω).ge (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hi))

theorem capEnergy_le_of_upTo (hp : ξ.Predictable H) {K : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, 0 < t → capEnergy (upTo t H) P ≤ K) :
    capEnergy H P ≤ K := by
  let U := fun j : ℕ => upTo (j+1) H
  let L := fun j ω => min 1 (pathEnergy (U j) ω)
  have hm (j) : Measurable (L j) := measurable_const.min (measurable_pathEnergy (hp.upTo _))
  refine le_trans (lintegral_mono ?_) ((lintegral_liminf_le (μ := P) (u := atTop) hm).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun j : ℕ =>
      h (j+1) (by positivity)).frequently))
  intro ω
  have hm' (j) : Measurable (fun y => energyDensity (U j) (y,ω)) :=
    ((hp.upTo _).measurable.comp measurable_prodMk_right).eNorm.pow_const (2:ℝ)
  have he : pathEnergy H ω ≤ liminf (fun j => pathEnergy (U j) ω) atTop := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hm')
    have ha : ∀ᵐ y ∂base d, 0 < y.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume) measurableSet_Ioi)
    filter_upwards [ha] with y hy
    suffices ht : Tendsto (fun j => energyDensity (U j) (y,ω)) atTop (𝓝 (energyDensity H (y,ω))) from
      ht.liminf_eq.ge
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y.1)] with n hn
    simp [U,energyDensity,upTo,hy,le_trans hn (le_add_of_nonneg_right zero_le_one)]
  exact (min_le_min le_rfl he).trans_eq (inf_liminf (1:ℝ≥0∞))

theorem PairProcess.cap_le_mean (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ξ.SimpleField F) (hv : ∀ t, D.value (upTo t F) (X t)) :
    capEnergy G P ≤ 100 * D.mean F := by
  refine capEnergy_le_of_upTo hx.gaussianField fun t ht => ?_
  simpa only [Real.toNNReal_coe] using hx.cap_restricted hr hs hv (show 0 < (t:ℝ) from ht)

end GaussianWhite
end LevyIntegration.Noise
