module

public import LevyIntegration.Gaussian.Continuous
public import LevyIntegration.Process.StoppedValue
public import LevyIntegration.Variance.Colored.Test
import all LevyIntegration.Process.StoppedValue

@[expose] public section

/-! # White and spatially colored Gaussian integral processes -/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}
variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

open ProbabilityTheory

theorem LocallyFiniteEnergy.stopAt_finite (he : LocallyFiniteEnergy H P)
    (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤) : ∀ᵐ ω ∂P, pathEnergy (Noise.stopAt τ H) ω ≠ ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => he.stopAt τ n),hf] with ω hω h
  obtain ⟨n,hn⟩ := cover_finite_time h
  simpa only [pathEnergy,energyDensity,upTo_stopAt_of_le hn] using hω n

theorem IsProcess.stoppedValue (hx : W.IsProcess H X)
    (hτ : IsStoppingTime ξ.F τ) (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    W.LocalIntegral (stopAt τ H) (MeasureTheory.stoppedValue X τ) := by
  obtain ⟨I,hi⟩ := W.exists_local (hx.predictable.stopAt hτ) (hx.finite.stopAt_finite hf)
  have hu := hx.stopped hτ hr
  apply hi.congr
  filter_upwards [hf,ae_all_iff.mpr fun n : ℕ => (hu.value n).locality hi] with ω h hu
  obtain ⟨n,hn⟩ := cover_finite_time h
  exact (hu n (ae_of_all _ fun y => upTo_stopAt_of_le hn H y)).symm.trans
    (stoppedProcess_eq_of_ge hn)

theorem IsProcess.stopped_indistinguishable (hx : W.IsProcess H X)
    (hτ : IsStoppingTime ξ.F τ) (hy : W.IsProcess (stopAt τ H) Y)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, stoppedProcess X τ t ω = Y t ω := by
  refine (hx.stopped hτ hr).indistinguishable hy ?_ hs
  filter_upwards [hr] with ω hω
  exact rightContinuous_capTime hω (τ ω)

/-- A single adapted continuous version started at zero. Completeness of
the filtration allows the exceptional paths to be replaced by zero. -/
theorem exists_continuous (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (he : LocallyFiniteEnergy H P) :
    ∃ X, W.IsProcess H X ∧ Adapted ξ.F X ∧ (∀ ω, X 0 ω = 0) ∧
      ∀ ω, Continuous (fun t => X t ω) := by
  classical
  obtain ⟨Y,hy,hc⟩ := W.continuous_ae hp he
  let A := {ω | Continuous (fun t => Y t ω) ∧ Y 0 ω = 0}
  let X := fun t => A.indicator (Y t)
  have hx : W.IsProcess H X := by
    apply hy.congr
    intro t
    filter_upwards [hc,hy.zero] with ω h1 h2
    exact (indicator_of_mem (show ω ∈ A from ⟨h1,h2⟩) _).symm
  refine ⟨X,hx,hx.adapted,fun ω => ?_,fun ω => ?_⟩
  · by_cases h : ω ∈ A
    · exact (indicator_of_mem h _).trans h.2
    exact indicator_of_notMem h _
  by_cases h : ω ∈ A
  · simp only [X,indicator_of_mem h]
    exact h.1
  simp only [X,indicator_of_notMem h]
  exact continuous_const

/-- The process represents the local Daniell extension at each time.
Every stopping time, including the value infinity, acts by restriction. -/
theorem continuous_local_martingale (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (he : LocallyFiniteEnergy H P) :
    ∃ X, W.IsProcess H X ∧ (∀ t, W.rule.Extension (upTo t H) (X t)) ∧
      Adapted ξ.F X ∧ (∀ ω, X 0 ω = 0) ∧ (∀ ω, Continuous (fun t => X t ω)) ∧
      Locally (fun Y => Martingale Y ξ.F P ∧ ∀ t, MemLp (Y t) 2 P) ξ.F X P ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime ξ.F τ →
        W.IsProcess (stopAt τ H) (stoppedProcess X τ) := by
  obtain ⟨X,hx,ha,hz,hc⟩ := W.exists_continuous hp he
  have hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω) :=
    ae_of_all _ fun ω _ => (hc ω).continuousWithinAt
  exact ⟨X,hx,fun t => (hx.value t).extension,ha,hz,hc,hx.locally_square_martingale hr,
    fun _ hτ => hx.stopped hτ hr⟩

theorem process_criterion (W : ξ.GaussianWhite) (hp : ξ.Predictable H) :
    (∃ X, W.IsProcess H X ∧ (∀ ω, Continuous (fun t => X t ω)) ∧
      Locally (fun Y => Martingale Y ξ.F P) ξ.F X P) ↔ LocallyFiniteEnergy H P := by
  refine ⟨fun ⟨_,hx,_⟩ => hx.finite,fun he => ?_⟩
  obtain ⟨X,hx,_,_,hc⟩ := W.exists_continuous hp he
  exact ⟨X,hx,hc,hx.local_martingale (ae_of_all _ fun ω _ => (hc ω).continuousWithinAt)⟩

variable {κ : Space d → ℝ}

/-- Spatial convolution precedes integration. The square condition applies
to the transformed field on every compact time interval. -/
structure IsColoredProcess (W : ξ.GaussianWhite) (κ : Space d → ℝ) (H : Field d Ω)
    (X : ℝ≥0 → Ω → ℝ) : Prop where
  kernel : Measurable κ
  predictable : ξ.Predictable H
  convolution : Convolvable κ H P
  process : W.IsProcess (color κ H) X

theorem IsColoredProcess.value (hx : W.IsColoredProcess κ H X) (t : ℝ≥0) :
    W.LocalColoredIntegral κ (upTo t H) (X t) := by
  refine ⟨hx.kernel,hx.predictable.upTo t,?_,?_⟩
  · filter_upwards [hx.convolution] with z hz
    by_cases h : 0 < z.1.1 ∧ z.1.1 ≤ (t:ℝ)
    · simpa only [upTo,indicator,mem_ofPred_eq,h,and_self,↓reduceIte] using hz
    simp [upTo,indicator,h]
  rw [color_upTo]
  exact hx.process.value t

theorem IsColoredProcess.stopped (hx : W.IsColoredProcess κ H X) (hτ : IsStoppingTime ξ.F τ)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    W.IsColoredProcess κ (stopAt τ H) (stoppedProcess X τ) := by
  refine ⟨hx.kernel,hx.predictable.stopAt hτ,?_,?_⟩
  · filter_upwards [hx.convolution] with z hz
    by_cases h : 0 < z.1.1 ∧ (z.1.1.toNNReal : WithTop ℝ≥0) ≤ τ z.2
    · simpa only [stopAt,indicator,mem_ofPred_eq,h,and_self,↓reduceIte] using hz
    simp only [stopAt,indicator,mem_ofPred_eq,ite_eq_right h,zero_mul]
    exact integrable_zero _ _ _
  rw [color_stopAt]
  exact hx.process.stopped hτ hr

theorem colored_process_criterion (W : ξ.GaussianWhite) (hk : Measurable κ)
    (hp : ξ.Predictable H) (hc : Convolvable κ H P) :
    (∃ X, W.IsColoredProcess κ H X ∧ (∀ ω, Continuous (fun t => X t ω)) ∧
      Locally (fun Y => Martingale Y ξ.F P) ξ.F X P) ↔ LocallyFiniteEnergy (color κ H) P := by
  rw [← W.process_criterion (hp.color hk)]
  exact ⟨fun ⟨X,hx,h⟩ => ⟨X,hx.process,h⟩,fun ⟨X,hx,h⟩ => ⟨X,⟨hk,hp,hc,hx⟩,h⟩⟩

end LevyIntegration.Noise.GaussianWhite
