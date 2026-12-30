module

public import LevyIntegration.DoleansDade.Product
public import LevyIntegration.Process.MarkedMartingale

@[expose] public section

/-! # The pure-jump Doléans–Dade product on a common event

The input may be a random predictable marked field. The integral and
the correction are constructed independently of the infinite product.
-/

open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {μ : Measure (Mark d)} {q : Mark d → ℝ}

/-- Deterministic path argument for a process with the prescribed jumps. -/
theorem SimpleSample.path_product (h : SimpleSample μ) (hn : ∀ a, 0 ≤ q a)
    (hi : Integrable (fun a => logGap (q a)) μ)
    {M : ℝ≥0 → ℝ} (hj : ∀ t : ℝ≥0, Tendsto M (𝓝[<] t) (𝓝 (M t - sliceValue μ q t)))
    (t : ℝ≥0) :
    Summable (fun s => |ddFactor (pathJump M t s) - 1|) ∧
    HasProd (fun s => ddFactor (pathJump M t s))
      (exp (-(rawPath μ (fun a => logGap (q a)) t))) := by
  let S := markTime (d := d) ⁻¹' Ioc 0 (t:ℝ)
  have he := pathJump_eq q hj t
  have hg : (fun a => logGap (S.indicator q a)) = S.indicator (fun a => logGap (q a)) := by
    funext a
    by_cases ha : a ∈ S <;> simp [ha]
  have hm : MeasurableSet S := measurable_markTime measurableSet_Ioc
  have hi' : Integrable (fun a => logGap (S.indicator q a)) μ := hg.symm ▸ hi.indicator hm
  have hp := h.ddProduct (q := S.indicator q) (indicator_nonneg (fun a _ => hn a)) hi'
  rw [hg, integral_indicator hm] at hp
  simp_rw [he]
  exact hp

namespace Noise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {R : MarkField d Ω}

def ddClock (ξ : Noise d P) (R : MarkField d Ω) (t : ℝ≥0) (ω : Ω) :=
  rawPath (ξ.N ω) (fun a => logGap (R ω a)) t

def ddProcess (ξ : Noise d P) (R : MarkField d Ω) (M : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) := exp (M t ω - ξ.ddClock R t ω)

theorem RealPredictable.ddClock_integrable (hR : ξ.RealPredictable R)
    (hn : ∀ ω a, 0 ≤ R ω a)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (fun a => logGap (R ω a)) (ξ.N ω) := by
  apply (hR.realtest measurable_logGap).integrable_sample
  refine ne_top_of_le_ne_top hf (lintegral_mono fun ω => lintegral_mono fun a => ?_)
  rw [Real.eNorm_of_nonneg (logGap_nonneg (hn ω a)), ENNReal.rpow_two,
    Real.eNorm_of_nonneg (hn ω a), ← ENNReal.ofReal_pow (hn ω a)]
  exact ENNReal.ofReal_le_ofReal ((logGap_le_half_sq (hn ω a)).trans
    (half_le_self (sq_nonneg _)))

/-- The adapted exponential is càdlàg, starts at one, and has the absolutely
convergent product over its driver's actual jumps at every time. -/
theorem RealPredictable.exists_doleansDade_process (hR : ξ.RealPredictable R)
    (hn : ∀ ω a, 0 ≤ R ω a)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t)) ∧
      Martingale M ξ.F P ∧ Adapted ξ.F (ξ.ddProcess R M) ∧
      ∀ᵐ ω ∂P, let X := fun t => M t ω
               let Y := fun t => ξ.ddProcess R M t ω
               IsCadlag X ∧ IsCadlag Y ∧ Y 0 = 1 ∧
               Monotone (fun t => ξ.ddClock R t ω) ∧
               ∀ t : ℝ≥0, 0 < Y t ∧
                 Summable (fun s => |ddFactor (pathJump X t s) - 1|) ∧
                 Y t = exp (X t) * ∏' s, ddFactor (pathJump X t s) ∧
                 (0 < t → Y t = Function.leftLim Y t * (1 + (X t - Function.leftLim X t))) := by
  obtain ⟨M,hM,ha,hpath,-⟩ := hR.exists_marked_process hf
  have hi := hR.ddClock_integrable hn hf
  refine ⟨M,hM,hR.marked_martingale hf hM ha,?_,?_⟩
  · intro t
    have hm := (hR.realtest measurable_logGap).raw_adapted hi t
    simp only [Noise.markUpTo, integral_indicator (measurable_markTime measurableSet_Ioc)] at hm
    exact Real.continuous_exp.measurable.comp ((ha t).sub hm)
  filter_upwards [ξ.ae_simpleSample,hpath,hi] with ω hs hm hω
  intro X Y
  obtain ⟨hz,hc,hj⟩ := hm
  have hclock := rawPath_cadlag hω
  refine ⟨hc, (hc.sub hclock).continuous_comp continuous_exp, ?_, ?_, ?_⟩
  · simp [Y, ddProcess, ddClock, rawPath, hz]
  · intro s t hst
    exact setIntegral_mono_set hω.integrableOn
      (ae_of_all _ fun a => logGap_nonneg (hn ω a))
      (ae_of_all _ fun _ h => ⟨h.1, h.2.trans (NNReal.coe_le_coe.mpr hst)⟩)
  · intro t
    obtain ⟨habs,hp⟩ := hs.path_product (hn ω) hω hj t
    refine ⟨exp_pos _,habs,?_,?_⟩
    · rw [hp.tprod_eq, ← exp_add]
      exact congrArg exp (sub_eq_add_neg _ _)
    · intro ht
      let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
      have hy : Tendsto Y (𝓝[<] t) _ := ((hj t).sub (rawPath_limits hω t).2).rexp
      have he : Function.leftLim X t = M t ω - sliceValue (ξ.N ω) (R ω) t :=
        leftLim_eq_of_tendsto (hj t)
      have hn' : 0 ≤ sliceValue (ξ.N ω) (R ω) t := integral_nonneg (hn ω)
      rw [he, leftLim_eq_of_tendsto hy, hs.slice_transform _ _ logGap_zero]
      change exp (M t ω - rawPath _ _ t) = _ * (1 + (M t ω - _))
      rw [sub_sub_cancel, ← exp_log (show 0 < 1 + sliceValue (ξ.N ω) (R ω) t by positivity),
        ← exp_add]
      unfold logGap
      congr 1
      ring

end Noise
end LevyIntegration
