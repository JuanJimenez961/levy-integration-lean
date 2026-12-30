module

public import LevyIntegration.Fubini.Bounds
public import LevyIntegration.Process.MarkedKernel

@[expose] public section

/-! # An L² compensated term plus an L¹ Poisson sum -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

variable {K D : Field d Ω} {F L : MarkField d Ω} {I : Ω → ℝ}

theorem integral_of_small (hp : ξ.Predictable K) (ha : ξ.admissible K)
    (hm : MemLp (uncurry (smallMark K)) 2 (P.prod ξ.intensity))
    (hi : ξ.CompensatedL2 (smallMark K) I) :
    ξ.IsIntegral K (ξ.largeDrift K + I) := by
  have h := hi.converges hp.smallMark (hp.smallMark.square_finite hm)
  have ht : TendstoInMeasure P
      (fun n ω => ξ.largeDrift K ω + ξ.centered (retain (smallMark K) n) ω)
      atTop (ξ.largeDrift K + I) := by
    rw [tendstoInMeasure_iff_norm] at h ⊢
    simpa only [Pi.add_apply,add_sub_add_left_eq_sub] using h
  refine ⟨ha,ht.congr (fun n => ?_) EventuallyEq.rfl⟩
  have hx (j : ℕ) := (ae_restrict_iff' (levelEvent_meas hp j)).mp (approx_split hp ha j n)
  filter_upwards [levelEvent_cover ha,ae_all_iff.mpr hx] with ω hω he
  obtain ⟨j,hj⟩ := hω
  have heq : retain (smallMark K) n ω = retain (ξ.small K j) n ω := by
    funext z
    exact congrArg (fun x => above n (χ (x*z.2))) (stopped_eq_of_mass_lt hj z.1)
  rw [he j hj,centered,centered,heq]

/-- Identify a split with the characteristic-cutoff construction.
The fields need only sum to the transformed mark. The compensated mark
need not itself be a deterministic truncation. -/
theorem integral_of_split (hp : ξ.Predictable K) (hq : ξ.RealPredictable F)
    (he : jump K = F+L) (hf : MemLp (uncurry F) 2 (P.prod ξ.intensity))
    (hl : Integrable (uncurry L) (P.prod ξ.intensity))
    (hd : ξ.AdjustedDrift K F D) (hi : ξ.CompensatedL2 F I) :
    ξ.IsIntegral K (fun ω => (∫ y, D (y,ω) ∂base d) + (∫ z, L ω z ∂ξ.N ω) + I ω) := by
  obtain ⟨hm,ht,hc⟩ := split_bounds hp he hf hl
  have hD := hd.identity hc
  have ha : ξ.admissible K := by
    filter_upwards [hD,split_moment hp he hf hl] with ω hω h
    have hu : Measurable (fun y => ξ.drift (K (y,ω))) :=
      ξ.measurable_drift.comp (hp.measurable.comp measurable_prodMk_right)
    simp only [characteristic,lintegral_add_left hu.eNorm]
    exact ENNReal.add_ne_top.mpr ⟨hω.1.hasFiniteIntegral.ne,h⟩
  obtain ⟨J,hj⟩ := exists_compensated hp.smallMark (hp.smallMark.square_finite hm)
  have hsub := hj.sub hi hp.smallMark hq hm hf
  have hs := hp.smallMark.difference hq
  have heq := hsub.eq_centered hs (hs.first_iff.mp hc)
  have hu := hp.jump.truncate 0
  have hA := integral_of_small hp ha hm hj
  refine ⟨ha,hA.2.congr_right ?_⟩
  filter_upwards [hD,heq,hs.integrable_sample (hs.first_iff.mp hc),
    hu.integrable_sample (hu.first_iff.mp ht)] with ω hω h hc' ht'
  have hh : L ω = retain (jump K) 0 ω + (smallMark K - F) ω := by
    rw [jump_split,he]
    simp only [Pi.sub_apply,Pi.add_apply]
    abel
  change J ω - I ω = (∫ z, (smallMark K - F) ω z ∂ξ.N ω) -
    ∫ z, (smallMark K - F) ω z ∂ξ.intensity at h
  change Integrable ((smallMark K - F) ω) (ξ.N ω) at hc'
  change Integrable (retain (jump K) 0 ω) (ξ.N ω) at ht'
  simp only [Pi.add_apply,largeDrift,hω.2,hh,integral_add ht' hc']
  unfold retain
  linarith only [h]

end LevyIntegration.Noise
