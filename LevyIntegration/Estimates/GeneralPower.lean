module

public import LevyIntegration.Estimates.Shift

@[expose] public section

/-! # Maximal moments including the uncompensated drift -/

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

theorem HasMoment.maximal_power (h : ξ.HasMoment q) (hp : 0 < p) (hpq : p ≤ q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {H : Field d Ω} {X : ℝ≥0 → Ω → ℝ}, ξ.Predictable H →
      ξ.IsIntegralProcess H X → (∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) →
      ∀ t, (∫⁻ ω, runningSup X t ω ^ p ∂P) ≤ (2:ℝ≥0∞)^p *
        (C * (∫⁻ ω, ξ.jumpPower q (upTo t H) ω ^ (p/q) ∂P) +
          ∫⁻ ω, ξ.residualMass q (upTo t H) ω ^ p ∂P) := by
  obtain ⟨C,hC,hc⟩ := h.normalized.maximal_power hp hpq
  refine ⟨1 + C,ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hC⟩,?_⟩
  intro H X hu hx hr t
  by_cases he : (∫⁻ ω, ξ.jumpPower q (upTo t H) ω ^ (p/q) ∂P) = ∞
  · rw [he,ENNReal.mul_top (by simp),top_add,ENNReal.mul_top (by positivity)]
    exact le_top
  have hm : Measurable (ξ.jumpPower q (upTo t H)) := by
    have hw := (hu.power_clock h.pos t).mono (ξ.F.le t) le_rfl
    simp_rw [show past (powerDensity q H) t = _ from funext (past_power h.pos H t)] at hw
    exact measurable_const.mul hw
  have ha := h.normalized_admissible (H := upTo t H)
    ((ae_lt_top (hm.pow_const (p/q)) he).mono fun _ hw =>
      ((ENNReal.rpow_lt_top_iff_of_pos (div_pos hp h.pos)).mp hw).ne)
  let V := fun s => X (min s t)
  let D := ξ.residualProcess q (upTo t H)
  have hv : ξ.IsIntegralProcess (upTo t H) V := hx.truncate_time t
  have hy : (ξ.normalizedNoise q).IsIntegralProcess (upTo t H) (V-D) := hv.normalized ha.locally
  have hz := residualProcess_continuous (hu.upTo t) hv.locally ha.locally
  have hyr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => (V-D) s ω) := by
    apply rightContinuous_left (Z := D) _ hz
    rw [sub_add_cancel]
    exact rightContinuous_min_ae hr t
  have ht := maximal_add_le hp (hy.adapted ((hu.upTo t).normalized q)) hyr D t
  rw [sub_add_cancel,show runningSup V t = runningSup X t from runningSup_min X t] at ht
  have hd := residualProcess_maximal (hu.upTo t) hv.locally ha.locally t hp
  have hj := hc ((hu.upTo t).normalized q) hy hyr t
  rw [upTo_min,min_self] at hd hj
  exact ht.trans (mul_le_mul' le_rfl (add_le_add
    (hj.trans (mul_le_mul' le_add_self le_rfl)) hd))

theorem GaussianWhite.pair_maximal_with_drift (W : ξ.GaussianWhite) (h : ξ.HasMoment q)
    (hp : 0 < p) (hpq : p ≤ q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {H G : Field d Ω} {X : ℝ≥0 → Ω → ℝ}, W.PairProcess H G X →
      (∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) →
      ∀ t, (∫⁻ ω, runningSup X t ω ^ p ∂P) ≤ (2:ℝ≥0∞)^p *
        ((2:ℝ≥0∞)^p * (C * (∫⁻ ω, ξ.jumpPower q (upTo t H) ω ^ (p/q) ∂P) +
          ∫⁻ ω, ξ.residualMass q (upTo t H) ω ^ p ∂P) +
          gaussianConstant p * ∫⁻ ω, pathEnergy (upTo t G) ω ^ (p/2) ∂P) := by
  obtain ⟨C,hC,hc⟩ := h.maximal_power hp hpq
  refine ⟨C,hC,?_⟩
  intro H G X hx hr t
  obtain ⟨J,Z,hj,hz,hu,rfl⟩ := hx.components
  have hjr := rightContinuous_left hr (ae_of_all _ hu)
  have hzr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z t ω) :=
    ae_of_all _ fun ω _ => (hu ω).continuousWithinAt
  exact (maximal_add_le hp (hj.adapted hx.jumpField) hjr Z t).trans
    (mul_le_mul' le_rfl (add_le_add (hc hx.jumpField hj hjr t)
      (hz.maximal_power hp (hpq.trans h.le_two) hzr t)))

/-- Three separate contributions to a maximal bound on a closed interval.
The assumptions concern only the mark law. The right side may be infinite.
A finite value gives an actual maximal p-moment. -/
theorem MixedBasis.maximal_with_drift (B : ξ.MixedBasis) (h : ξ.HasMoment q)
    (hp : 0 < p) (hpq : p ≤ q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {H : Field d Ω} {X : ℝ≥0 → Ω → ℝ}, B.IsProcess H X →
      (∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) →
      ∀ t, (∫⁻ ω, runningSup X t ω ^ p ∂P) ≤ (2:ℝ≥0∞)^p *
        ((2:ℝ≥0∞)^p * (C * (∫⁻ ω, ξ.jumpPower q (upTo t H) ω ^ (p/q) ∂P) +
          ∫⁻ ω, ξ.residualMass q (upTo t H) ω ^ p ∂P) +
          gaussianConstant p * ∫⁻ ω, pathEnergy (upTo t (B.σ • H)) ω ^ (p/2) ∂P) := by
  obtain ⟨C,hC,hc⟩ := B.white.pair_maximal_with_drift h hp hpq
  exact ⟨C,hC,fun hx => hc (B.pair_process_iff.mp hx)⟩

end LevyIntegration.Noise
