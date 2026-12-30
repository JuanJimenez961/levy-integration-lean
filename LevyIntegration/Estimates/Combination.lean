module

public import LevyIntegration.Estimates.Scaled

@[expose] public section

/-! # Maximal moments for sums of integrals -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

open MaximalInequality
variable {F : ST d × Ω → ℝ≥0∞} {K : ℝ≥0∞} {p q : ℝ} {t : ℝ≥0}

open GaussianWhite
variable {B : ξ.MixedBasis} {W : ξ.GaussianWhite} {I J : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

omit m in
theorem sum_power_bound (hp : 0 < p) (a b : ℝ≥0∞) :
    (a+b)^p ≤ (2:ℝ≥0∞)^p * (a^p + b^p) := by
  have hs : a + b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (ENNReal.rpow_le_rpow hs hp.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  apply mul_le_mul' le_rfl
  rcases le_total a b with hl|hl
  · rw [max_eq_right hl]
    exact le_add_self
  rw [max_eq_left hl]
  exact le_self_add

omit m in
theorem runningSup_add (X Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    runningSup (X+Y) t ω ≤ runningSup X t ω + runningSup Y t ω := by
  apply iSup_le
  intro r
  exact (eNorm_add_le _ _).trans (add_le_add (le_runningSup X r.property ω)
    (le_runningSup Y r.property ω))

theorem maximal_add_le (hp : 0 < p) (ha : Adapted ξ.F X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    (∫⁻ ω, runningSup (X+Y) t ω ^ p ∂P) ≤
      (2:ℝ≥0∞)^p * ((∫⁻ ω, runningSup X t ω ^ p ∂P) + ∫⁻ ω, runningSup Y t ω ^ p ∂P) := by
  rw [← lintegral_add_left' ((runningSup_aemeasurable ha hr t).pow_const p),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num))]
  exact lintegral_mono fun ω => (ENNReal.rpow_le_rpow
    (runningSup_add X Y t ω) hp.le).trans (sum_power_bound hp _ _)

theorem GaussianWhite.IsProcess.maximal_two (hx : W.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) (t : ℝ≥0) :
    (∫⁻ ω, runningSup X t ω ^ (2:ℝ) ∂P) ≤ 4 * fieldEnergy (upTo t H) P := by
  by_cases he : fieldEnergy (upTo t H) P = ∞
  · rw [he,ENNReal.mul_top (by norm_num)]
    exact le_top
  let Y := fun s => X (min s t)
  have hY : W.IsProcess (upTo t H) Y := by
    refine ⟨hx.predictable.upTo t,fun s => ?_⟩
    rw [upTo_min]
    exact hx.value _
  have hf : LocallySquareIntegrable (upTo t H) P := by
    intro s
    refine ne_top_of_le_ne_top he (fieldPower_mono (q := 2) (by norm_num) P ?_)
    intro z
    simp only [upTo,indicator,mem_ofPred_eq]
    split_ifs <;> simp
  have hy : ∀ᵐ ω ∂P, IsRightContinuous (fun s => Y s ω) := rightContinuous_min_ae hr t
  have he' : runningSup Y t = runningSup X t := runningSup_min X t
  have hd := doob_two (hY.martingale hf) (fun s => (hY.integral hf s).memLp) hy t
  have hi := (W.extension_iff (hx.predictable.upTo t) he).mp (hx.value t).extension
  rwa [he',show Y t = X t from congrArg X (min_self _),hi.energy_eq] at hd

def gaussianConstant (p : ℝ) : ℝ≥0∞ :=
  if p = 2 then 4 else 1 + ENNReal.ofReal (1 / (1-p/2))

theorem gaussianConstant_ne_top (p : ℝ) : gaussianConstant p ≠ ∞ := by
  unfold gaussianConstant
  split <;> simp

theorem GaussianWhite.IsProcess.maximal_power (hx : W.IsProcess H X) (hp : 0 < p) (hp' : p ≤ 2)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) (t : ℝ≥0) :
    (∫⁻ ω, runningSup X t ω ^ p ∂P) ≤
      gaussianConstant p * ∫⁻ ω, pathEnergy (upTo t H) ω ^ (p/2) ∂P := by
  rcases hp'.eq_or_lt with rfl|h
  · norm_num only [gaussianConstant,ite_true,div_self (by norm_num : (2:ℝ) ≠ 0),ENNReal.rpow_one]
    exact hx.maximal_two hr t
  rw [gaussianConstant,ite_eq_right h.ne]
  exact hx.maximal_fractional hr t hp h

end LevyIntegration.Noise
