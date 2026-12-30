module

public import LevyIntegration.Kernel.Grid
import all LevyIntegration.Gaussian.CellLocal

@[expose] public section

/-! # Recovering the Gaussian energy and clipped jump intensity from simple tests -/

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

theorem markVariation_at (ξ : Noise d P) (R : MarkField d Ω) (ω : Ω) (t : ℝ≥0) :
    ξ.markVariation R ω t = ∫ a, markUpTo t R ω a ^ 2 ∂ξ.N ω := by
  rw [markVariation,cumulative,← integral_indicator (measurable_markTime measurableSet_Ioc)]
  apply integral_congr_ae
  filter_upwards with a
  simp only [markUpTo,indicator]
  split <;> simp

/-- A bound on capped quadratic variation, uniform over positive horizons. -/
def VariationBound (B : ξ.KernelModel) (H : Field d Ω) (c : ℝ≥0∞) : Prop :=
  ∀ t : ℝ≥0, 0 < t →
    (∫⁻ ω, min 1 (ENNReal.ofReal (B.quadraticVariation H ω t)) ∂P) ≤ 100*c

theorem variation_of_simple (B : ξ.KernelModel) (hw : B.FiniteWindows) (hs : ξ.SimpleField H) :
    B.VariationBound H ((B.rule hw).mean H) := by
  obtain ⟨X,hx,had,hc⟩ := (hw.simple hs).locally.exists_cadlag hs.1
  intro t ht
  have hv := hx.gridVariation (hc.mono fun _ h => h.isRightContinuous) (show 0 < (t:ℝ) from ht)
  exact (B.rule hw).variation_bound hs hx.value had (show 0 < (t:ℝ) from ht) hv

theorem VariationBound.gaussian {c : ℝ≥0∞} (hv : B.VariationBound H c)
    (hh : ξ.Predictable H) (ha : B.LocallyAdmissible H) :
    capEnergy (B.σ * H) P ≤ 100*c := by
  have hp := B.diffusion_pred.mul hh
  apply capEnergy_le_of_upTo hp
  intro t ht
  refine le_trans (lintegral_mono_ae ?_) (hv t ht)
  filter_upwards [ha.energy hh t] with ω h
  have he : bracket (B.σ * H) (B.σ * H) t ω = (pathEnergy (upTo t (B.σ * H)) ω).toReal :=
    GaussianWhite.diagonal_covariation (hp.upTo _) ω
  simp only [quadraticVariation,realPath,Pi.add_apply,Real.toNNReal_coe,he]
  exact min_le_min le_rfl ((ENNReal.ofReal_toReal h).ge.trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))))

theorem cap_gaussian (B : ξ.KernelModel) (hw : B.FiniteWindows) (hs : ξ.SimpleField H) :
    capEnergy (B.σ * H) P ≤ 100 * (B.rule hw).mean H :=
  (B.variation_of_simple hw hs).gaussian hs.1 (hw.simple hs).locally

theorem markCap_le_of_upTo (hr : ξ.RealPredictable R) {C : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, 0 < t → ξ.markCap cutSquare (markUpTo t R) ≤ C) :
    ξ.markCap cutSquare R ≤ C := by
  let U := fun j : ℕ => markUpTo (j+1) R
  have hm (j) : Measurable (fun ω => min 1 (ξ.markMass cutSquare (U j) ω)) :=
    measurable_const.min ((hr.markUpTo _).markMass cutSquare_meas)
  refine le_trans (lintegral_mono ?_) ((lintegral_liminf_le (μ := P) (u := atTop) hm).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun j : ℕ =>
      h (j+1) (by positivity)).frequently))
  intro ω
  have hm' (j) : Measurable (fun a => cutSquare (U j ω a)) :=
    cutSquare_meas.comp ((hr.markUpTo _).path ω)
  have he : ξ.markMass cutSquare R ω ≤ liminf (fun j => ξ.markMass cutSquare (U j) ω) atTop := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hm')
    have ha : ∀ᵐ a ∂ξ.intensity, 0 < markTime a := by
      rw [ae_iff]
      simp only [not_lt]
      exact ξ.intensity_nonpositive_time
    filter_upwards [ha] with a ha
    suffices ht : Tendsto (fun j => cutSquare (U j ω a)) atTop (𝓝 (cutSquare (R ω a))) from
      ht.liminf_eq.ge
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (markTime a))] with n hn
    simp [U,markUpTo,ha,le_trans hn (le_add_of_nonneg_right zero_le_one)]
  exact (min_le_min le_rfl he).trans_eq (inf_liminf (1:ℝ≥0∞))

theorem VariationBound.jump {c : ℝ≥0∞} (hv : B.VariationBound H c)
    (hh : ξ.Predictable H) (ha : B.LocallyAdmissible H) :
    ξ.markCap cutSquare (scaleMark H B.K) ≤ 800*c := by
  apply markCap_le_of_upTo (B.mark_pred.scaleMark hh)
  intro t ht
  have hg := (B.diffusion_pred.mul hh).upTo t
  have hu := ((B.mark_pred.scaleMark hh).markUpTo t).reverse_square (ha.marks hh t)
  rw [show (800:ℝ≥0∞) = 8 * 100 by norm_num,mul_assoc]
  refine hu.trans (mul_le_mul' le_rfl ((lintegral_mono ?_).trans (hv t ht)))
  intro ω
  have he : bracket (B.σ * H) (B.σ * H) t ω = (pathEnergy (upTo t (B.σ * H)) ω).toReal :=
    GaussianWhite.diagonal_covariation hg ω
  simp only [quadraticVariation,realPath,Pi.add_apply,Real.toNNReal_coe,he,markVariation_at]
  exact min_le_min le_rfl (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left ENNReal.toReal_nonneg))

theorem cap_jump (B : ξ.KernelModel) (hw : B.FiniteWindows) (hs : ξ.SimpleField H) :
    ξ.markCap cutSquare (scaleMark H B.K) ≤ 800 * (B.rule hw).mean H :=
  (B.variation_of_simple hw hs).jump hs.1 (hw.simple hs).locally

end KernelModel
end LevyIntegration.Noise
