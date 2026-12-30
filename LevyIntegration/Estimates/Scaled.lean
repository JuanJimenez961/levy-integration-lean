module

public import LevyIntegration.Estimates.SmallMaximal
public import LevyIntegration.Estimates.Maximal

@[expose] public section

/-! # Maximal estimates in terms of the actual jump intensity -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {p q : ℝ} {t : ℝ≥0} {I J : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

open MaximalInequality
variable {s : ℝ≥0}

/-- The integrated q-th power of jumps against their intensity. -/
def jumpPower (ξ : Noise d P) (q : ℝ) (H : Field d Ω) (ω : Ω) : ℝ≥0∞ :=
  ξ.momentRate q * pathPower q H ω

theorem jumpPower_eq (hp : ξ.Predictable H) (hq : 0 < q) (ω : Ω) :
    ξ.jumpPower q H ω = ∫⁻ a, ‖jump H ω a‖ₑ ^ q ∂ξ.intensity :=
  (jump_power_path hp hq ω).symm

def jumpPowerDensity (ξ : Noise d P) (q : ℝ) (H : Field d Ω) (z : ST d × Ω) : ℝ≥0∞ :=
  ξ.momentRate q * powerDensity q H z

theorem MomentAssumptions.past_eq (h : ξ.MomentAssumptions q) (H : Field d Ω) (t : ℝ≥0) (ω : Ω) :
    past (ξ.jumpPowerDensity q H) t ω = ξ.jumpPower q (upTo t H) ω := by
  rw [jumpPower,← past_power h.pos]
  exact lintegral_const_mul' _ _ h.finite

/-- All exponents up to the available moment, with the intensity inside
the power. The constants can be chosen independently of the integrand. -/
theorem MomentAssumptions.maximal_power (h : ξ.MomentAssumptions q)
    (hp : 0 < p) (hpq : p ≤ q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {H : Field d Ω} {X : ℝ≥0 → Ω → ℝ}, ξ.Predictable H →
      ξ.IsIntegralProcess H X → (∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) →
      ∀ t, (∫⁻ ω, runningSup X t ω ^ p ∂P) ≤
        C * ∫⁻ ω, ξ.jumpPower q (upTo t H) ω ^ (p/q) ∂P := by
  rcases hpq.eq_or_lt with rfl|hl
  · obtain ⟨C,hC,hc⟩ := h.maximal
    refine ⟨C,hC,fun hu hx hr t => ?_⟩
    simp only [jumpPower,div_self hp.ne',ENNReal.rpow_one,lintegral_const_mul' _ _ h.finite]
    exact hc hu hx hr t
  obtain ⟨C,hC⟩ := h.estimate
  refine ⟨1 + C * ENNReal.ofReal (1/(1-p/q)),ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,?_⟩
  intro H X hu hx hr t
  have hv : ξ.StoppedMoment X t q (ξ.jumpPowerDensity q H) C := by
    refine ⟨hx.adapted hu,fun r => ?_,fun τ hτ _ => ?_⟩
    · have he : past (ξ.jumpPowerDensity q H) r =
          fun ω => ξ.momentRate q * past (powerDensity q H) r ω := by
        funext ω
        exact lintegral_const_mul' _ _ h.finite
      rw [he]
      exact measurable_const.mul (hu.power_clock h.pos r)
    have hw := (hu.stopAt hτ).upTo t
    have hi := hx.stopped hu hτ hr t
    refine ⟨IsIntegral.aemeasurable hi hw,?_⟩
    have he (ω) : past (ξ.jumpPowerDensity q H) (capTime t (τ ω)) ω =
        ξ.momentRate q * pathPower q (upTo t (stopAt τ H)) ω := by
      rw [power_stopped h.pos]
      exact lintegral_const_mul' _ _ h.finite
    simp_rw [he]
    rw [lintegral_const_mul' _ _ h.finite,← mul_assoc]
    exact hC hw hi
  simpa only [h.past_eq] using hv.maximal hr hp hl

end LevyIntegration.Noise
