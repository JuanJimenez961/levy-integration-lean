module

public import LevyIntegration.Mixed.Convergence
public import LevyIntegration.Gaussian.Version

@[expose] public section

/-! # The càdlàg integral against the full Lévy basis -/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.MixedBasis

open GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {B : ξ.MixedBasis} {H G : Field d Ω} {I J : Ω → ℝ}
variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

def LocallyAdmissible (B : ξ.MixedBasis) (H : Field d Ω) : Prop :=
  ∀ t, B.Admissible (upTo t H)

structure IsProcess (B : ξ.MixedBasis) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) : Prop where
  predictable : ξ.Predictable H
  value : ∀ t, B.IsIntegral (upTo t H) (X t)

omit m in
theorem upTo_smul (c : ℝ) (t : ℝ≥0) (H : Field d Ω) :
    upTo t (c • H) = c • upTo t H := by
  funext z
  simp only [upTo,indicator,Pi.smul_apply]
  split <;> simp

omit m in
theorem stopAt_smul (c : ℝ) (τ : Ω → WithTop ℝ≥0) (H : Field d Ω) :
    stopAt τ (c • H) = c • stopAt τ H := by
  funext z
  simp only [stopAt,indicator,Pi.smul_apply]
  split <;> simp

theorem locally_iff (B : ξ.MixedBasis) (hp : ξ.Predictable H) :
    B.LocallyAdmissible H ↔ ξ.LocallyAdmissible H ∧ LocallyFiniteEnergy (B.σ • H) P := by
  simp only [LocallyAdmissible,Noise.LocallyAdmissible,LocallyFiniteEnergy,upTo_smul,
    fun t => B.admissible_iff (hp.upTo t),forall_and]

theorem IsProcess.locally (hx : B.IsProcess H X) : B.LocallyAdmissible H :=
  fun t => (hx.value t).admissible

theorem IsProcess.congr (hx : B.IsProcess H X) (he : ∀ t, X t =ᵐ[P] Y t) :
    B.IsProcess H Y :=
  ⟨hx.predictable,fun t => (hx.value t).congr (he t)⟩

theorem IsProcess.unique (hx : B.IsProcess H X) (hy : B.IsProcess H Y) (t : ℝ≥0) :
    X t =ᵐ[P] Y t :=
  (hx.value t).unique (hy.value t)

theorem IsProcess.indistinguishable (hx : B.IsProcess H X) (hy : B.IsProcess H Y)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  filter_upwards [hr,hs,ae_all_iff.mpr (fun j => hx.unique hy (denseSeq ℝ≥0 j))]
    with ω hω hω' he
  intro t
  apply tendsto_nhds_unique_of_frequently_eq (hω t).tendsto (hω' t).tendsto
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨s,hs,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < s from hs)
  exact ⟨_, hsub hj, he j⟩

theorem process_add (hp : ξ.Predictable H) (hx : ξ.IsIntegralProcess H X)
    (hy : B.white.IsProcess (B.σ • H) Y) : B.IsProcess H (X+Y) := by
  refine ⟨hp,fun t => of_components (hp.upTo t) (hx t) ?_⟩
  rw [← upTo_smul]
  exact hy.value t

/-- Every version splits into a jump and drift process plus a continuous
Gaussian integral. The Gaussian integrand already includes the scale. -/
theorem IsProcess.components (hx : B.IsProcess H X) :
    ∃ J Z, ξ.IsIntegralProcess H J ∧ B.white.IsProcess (B.σ • H) Z ∧
      (∀ ω, Continuous (fun t => Z t ω)) ∧ X = J + Z := by
  obtain ⟨hj,hg⟩ := (B.locally_iff hx.predictable).mp hx.locally
  obtain ⟨Z,hz,_,_,hc⟩ := B.white.exists_continuous (hx.predictable.smul B.σ) hg
  obtain ⟨J,hJ⟩ := integral_process_exists hx.predictable hj
  have he := hx.unique (process_add hx.predictable hJ hz)
  refine ⟨X-Z,Z,fun t => ⟨(hJ t).1,(hJ t).2.congr_right ?_⟩,hz,hc,(sub_add_cancel _ _).symm⟩
  simpa only [Pi.add_apply,Pi.sub_apply,add_sub_cancel_right] using
    ((he t).symm.sub (EventuallyEq.refl (ae P) (Z t)))

theorem IsProcess.adapted (hx : B.IsProcess H X) : Adapted ξ.F X := by
  obtain ⟨J,Z,hj,hz,_,rfl⟩ := hx.components
  exact fun t => (hj.adapted hx.predictable t).add (hz.adapted t)

theorem IsProcess.stopped (hx : B.IsProcess H X) (hτ : IsStoppingTime ξ.F τ)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    B.IsProcess (stopAt τ H) (stoppedProcess X τ) := by
  obtain ⟨J,Z,hj,hz,hc,rfl⟩ := hx.components
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => J t ω) := by
    filter_upwards [hr] with ω hω
    intro t
    have he : (fun s => (J + Z) s ω) - (fun s => Z s ω) = fun s => J s ω := by
      funext s
      simp
    rw [← he]
    exact (hω t).sub (hc ω).continuousWithinAt
  have hu := hz.stopped hτ (ae_of_all _ fun ω _ => (hc ω).continuousWithinAt)
  rw [stopAt_smul] at hu
  exact process_add (hx.predictable.stopAt hτ) (hj.stopped hx.predictable hτ hrc) hu

theorem IsProcess.stopped_indistinguishable (hx : B.IsProcess H X) (hτ : IsStoppingTime ξ.F τ)
    (hy : B.IsProcess (stopAt τ H) Y) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, stoppedProcess X τ t ω = Y t ω := by
  refine (hx.stopped hτ hr).indistinguishable hy ?_ hs
  filter_upwards [hr] with ω hω
  exact rightContinuous_capTime hω (τ ω)

theorem IsProcess.stoppedValue (hx : B.IsProcess H X)
    (hτ : IsStoppingTime ξ.F τ) (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    B.IsIntegral (stopAt τ H) (MeasureTheory.stoppedValue X τ) := by
  obtain ⟨J,Z,hj,hz,hc,rfl⟩ := hx.components
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => J t ω) := by
    filter_upwards [hr] with ω hω
    intro t
    have he : (fun s => (J + Z) s ω) - (fun s => Z s ω) = fun s => J s ω := by
      funext s
      simp
    rw [← he]
    exact (hω t).sub (hc ω).continuousWithinAt
  have hu := hz.stoppedValue hτ hf (ae_of_all _ fun ω _ => (hc ω).continuousWithinAt)
  rw [stopAt_smul] at hu
  exact of_components (hx.predictable.stopAt hτ) (hj.stoppedValue hx.predictable hτ hf hrc) hu

/-- One càdlàg version on the whole half-line, with its continuous local
martingale part explicitly given by the scaled Gaussian integral. -/
theorem exists_decomposition (B : ξ.MixedBasis) (hp : ξ.Predictable H)
    (ha : B.LocallyAdmissible H) :
    ∃ J Z, ξ.IsIntegralProcess H J ∧ (∀ ω, IsCadlag (fun t => J t ω)) ∧
      B.white.IsProcess (B.σ • H) Z ∧ (∀ ω, Continuous (fun t => Z t ω)) ∧
      ProbabilityTheory.Locally (fun Y => Martingale Y ξ.F P) ξ.F Z P ∧
      B.IsProcess H (J+Z) := by
  obtain ⟨hj,hg⟩ := (B.locally_iff hp).mp ha
  obtain ⟨J,hJ,_,hc⟩ := hj.exists_cadlag hp
  obtain ⟨Z,hZ,_,_,hd⟩ := B.white.exists_continuous (hp.smul B.σ) hg
  exact ⟨J,Z,hJ,hc,hZ,hd,hZ.local_martingale
    (ae_of_all _ fun ω _ => (hd ω).continuousWithinAt),process_add hp hJ hZ⟩

theorem exists_cadlag_stopped (B : ξ.MixedBasis) (hp : ξ.Predictable H)
    (ha : B.LocallyAdmissible H) :
    ∃ X, B.IsProcess H X ∧ Adapted ξ.F X ∧ (∀ ω, IsCadlag (fun t => X t ω)) ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime ξ.F τ →
        B.IsProcess (stopAt τ H) (stoppedProcess X τ) := by
  obtain ⟨J,Z,_,hc,_,hd,_,hx⟩ := B.exists_decomposition hp ha
  have hr (ω) : IsCadlag (fun t => (J+Z) t ω) := (hc ω).add (hd ω).isCadlag
  exact ⟨_,hx,hx.adapted,hr,fun _ hτ => hx.stopped hτ
    (ae_of_all _ fun ω => (hr ω).isRightContinuous)⟩

theorem process_criterion (B : ξ.MixedBasis) (hp : ξ.Predictable H) :
    (∃ X, B.IsProcess H X ∧ Adapted ξ.F X ∧ ∀ ω, IsCadlag (fun t => X t ω)) ↔
      ∀ t, ∀ᵐ ω ∂P, (∫⁻ y, ξ.characteristic (upTo t H (y,ω)) +
        ‖B.σ * upTo t H (y,ω)‖ₑ ^ (2:ℝ) ∂base d) ≠ ∞ := by
  refine ⟨fun ⟨_,hx,_⟩ => hx.locally,fun h => ?_⟩
  obtain ⟨X,hx,ha,hc,_⟩ := B.exists_cadlag_stopped hp h
  exact ⟨X,hx,ha,hc⟩

end LevyIntegration.Noise.MixedBasis
