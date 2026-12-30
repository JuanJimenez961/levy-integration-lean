module

public import LevyIntegration.Estimates.PowerMean
public import LevyIntegration.Calculus.Increments

@[expose] public section

/-! # Martingales under a finite power moment -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {p q : ℝ} {t : ℝ≥0} {I J : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

open MaximalInequality
variable {s : ℝ≥0}

omit m in
theorem abs_upTo_le (hst : s ≤ t) (H : Field d Ω) (z : ST d × Ω) :
    |upTo s H z| ≤ |upTo t H z| := by
  have h : (s:ℝ) ≤ t := hst
  simp only [upTo,indicator,mem_ofPred_eq]
  split_ifs <;> first | exact le_rfl | grind

theorem fieldPower_mono (hq : 0 < q) (P : Measure Ω) (h : ∀ z, |G z| ≤ |H z|) :
    fieldPower q G P ≤ fieldPower q H P := by
  apply lintegral_mono
  intro ω
  apply lintegral_mono
  intro y
  simp only [powerDensity,Real.eNorm_eq_ofReal_abs]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h (y,ω))) hq.le

theorem MomentAssumptions.martingale (h : ξ.MomentAssumptions q) (hq : 1 ≤ q)
    (hp : ξ.Predictable H) (hx : ξ.IsIntegralProcess H X)
    (he : ∀ t, ξ.momentRate q * fieldPower q (upTo t H) P ≠ ∞) :
    Martingale X ξ.F P := by
  have := ξ.isProbability
  have hi (t) : Integrable (X t) P :=
    (h.memLp (hp.upTo t) (hx t) (he t)).integrable (by
      simpa using ENNReal.ofReal_le_ofReal hq)
  refine ⟨(hx.adapted hp).stronglyAdapted,fun s t hst => EventuallyEq.symm ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (ξ.F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (hx.adapted hp s).aestronglyMeasurable
  intro A ha _
  let K := A.indicator (fun _ => (1:ℝ))
  have hk : Measurable[ξ.F s] K := measurable_const.indicator ha
  have hu := ξ.jump_laws.increment (H := H) (X := X) (fun u => ⟨hp.upTo u,hx u⟩) hst hk
  have hb : ∀ z, |(intervalWeight d s t K * H) z| ≤ |upTo t H z| := by
    intro z
    have hs := s.coe_nonneg
    by_cases hz : z.2 ∈ A
    · simp only [Pi.mul_apply,intervalWeight,K,upTo,indicator,mem_Ioc,mem_ofPred_eq,hz,
        ite_true]
      split_ifs <;> simp
      grind
    simp [K,intervalWeight,indicator,hz]
  have hv := h.mean_zero hq hu.1 hu.2
    (ne_top_of_le_ne_top (he t) (mul_le_mul' le_rfl (fieldPower_mono h.pos P hb)))
  have he' : K * (X t - X s) = A.indicator (X t - X s) := by
    funext ω
    by_cases hz : ω ∈ A <;> simp [K,hz]
  rw [he',integral_indicator (ξ.F.le _ _ ha),
    show X t - X s = fun ω => X t ω - X s ω from rfl,
    integral_sub (hi t).integrableOn (hi s).integrableOn,sub_eq_zero] at hv
  exact hv.symm

omit m in
theorem upTo_min (s t : ℝ≥0) (H : Field d Ω) :
    upTo s (upTo t H) = upTo (min s t) H := by
  funext z
  simp only [upTo,indicator,mem_ofPred_eq,NNReal.coe_min,le_min_iff]
  split_ifs <;> grind

theorem rightContinuous_min_ae (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun u => X u ω)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, IsRightContinuous (fun s => X (min s t) ω) := by
  filter_upwards [hr] with ω hω
  have hu (s) : capTime s (↑t) = min s t := WithTop.coe_injective (by
    rw [capTime_coe,WithTop.coe_min])
  simpa only [hu] using rightContinuous_capTime hω t

omit m in
theorem runningSup_min (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    runningSup (fun s => X (min s t)) t = runningSup X t := by
  funext ω
  unfold runningSup
  exact iSup_congr fun s => by simp only [min_eq_left (show (s:ℝ≥0) ≤ t from s.property)]

theorem IsIntegralProcess.truncate_time (hx : ξ.IsIntegralProcess H X) (t : ℝ≥0) :
    ξ.IsIntegralProcess (upTo t H) (fun s => X (min s t)) := by
  intro s
  rw [upTo_min]
  exact hx _

theorem MomentAssumptions.doob (h : ξ.MomentAssumptions q) (hq : 1 < q)
    (hp : ξ.Predictable H) (hx : ξ.IsIntegralProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun u => X u ω))
    (he : ξ.momentRate q * fieldPower q (upTo t H) P ≠ ∞) :
    (∫⁻ ω, runningSup X t ω ^ q ∂P) ≤
      ENNReal.ofReal ((q/(q-1)) ^ q) * ∫⁻ ω, ‖X t ω‖ₑ ^ q ∂P := by
  have := ξ.isProbability
  let Y := fun s => X (min s t)
  have hY : ξ.IsIntegralProcess (upTo t H) Y := hx.truncate_time t
  have hf (s) : ξ.momentRate q * fieldPower q (upTo s (upTo t H)) P ≠ ∞ := by
    refine ne_top_of_le_ne_top he (mul_le_mul' le_rfl (fieldPower_mono h.pos P ?_))
    intro z
    simp only [upTo,indicator,mem_ofPred_eq]
    split_ifs <;> simp
  have hy : ∀ᵐ ω ∂P, IsRightContinuous (fun s => Y s ω) := rightContinuous_min_ae hr t
  have he' : runningSup Y t = runningSup X t := runningSup_min X t
  have hd := MaximalInequality.doob hq (h.martingale hq.le (hp.upTo t) hY hf)
    (fun s => h.memLp ((hp.upTo t).upTo s) (hY s) (hf s)) hy t
  rwa [he',show Y t = X t from congrArg X (min_self _)] at hd

end LevyIntegration.Noise
