module

public import LevyIntegration.Canonical
public import LevyIntegration.Continuity
public import LevyIntegration.SimpleLinear

@[expose] public section

/-! # The Daniell integral on the domain of finite characteristics -/
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R : MarkField d Ω} {H G : Field d Ω} {p : ℝ}


namespace Noise
variable {I : Ω → ℝ}

theorem simple_exists (ξ : Noise d P) : ξ.SimpleExistence :=
  fun _ hF => integral_exists hF.1 hF.admissible

theorem simple_continuity (ξ : Noise d P) : ξ.SimpleContinuityInput :=
  fun hp hi ht => ξ.tendsto_of_characteristic hp hi ht

/-- Under an admissible envelope, pointwise convergence of the integrands to zero
gives convergence in probability of their stochastic integrals. -/
theorem dominated_limit (hH : ξ.Predictable H) (ha : ξ.admissible H)
    {F : ℕ → Field d Ω} {J : ℕ → Ω → ℝ}
    (hF : ∀ j, ξ.Predictable (F j)) (hi : ∀ j, ξ.IsIntegral (F j) (J j))
    (hb : ∀ j z, |F j z| ≤ |H z|) (ht : ∀ z, Tendsto (fun j => F j z) atTop (𝓝 0)) :
    TendstoInMeasure P J atTop (fun _ => 0) :=
  ξ.tendsto_of_characteristic hF hi (ξ.characteristic_dct hH ha hF hb ht)

theorem IsIntegral.daniell (hi : ξ.IsIntegral H I) (hH : ξ.Predictable H) :
    ξ.Daniell H I := by
  obtain ⟨S, hS, hb, ht⟩ := ξ.simple_approximation hH
  have he : ∀ z, Tendsto (fun j => H z - S j z) atTop (𝓝 0) := fun z => by
    simpa using (tendsto_const_nhds (x := H z)).sub (ht z)
  refine ⟨S, hS, ?_, ?_⟩
  · intro F J hF hdom hj
    refine dominated_limit hH hi.1 (fun j => (hF j).1) hj
      (fun j z => (hdom j z).trans (hb j z)) (fun z => ?_)
    exact squeeze_zero_norm (fun j => hdom j z) (by simpa using (he z).abs)
  · choose K hK using fun j => ξ.simple_exists (S j) (hS j)
    refine ⟨K, hK, ?_⟩
    have hd := dominated_limit hH hi.1 (fun j => hH.sub (hS j).1)
      (fun j => ξ.linear hH (hS j).1 hi (hK j)) hb he
    rw [tendstoInMeasure_iff_norm] at hd ⊢
    intro ε hε
    simpa only [Pi.sub_apply, sub_zero, norm_sub_rev (I _) (K _ _)] using hd ε hε

/-- On the characteristic domain, extending the simple integral by
Daniell convergence gives precisely the cutoff limit. -/
theorem integral_iff_daniell (hH : ξ.Predictable H) (ha : ξ.admissible H) :
    ξ.IsIntegral H I ↔ ξ.Daniell H I := by
  refine ⟨fun h => h.daniell hH, fun h => ?_⟩
  obtain ⟨J,hj⟩ := integral_exists hH ha
  exact ⟨ha, hj.2.congr (fun _ => EventuallyEq.refl _ _)
    ((hj.daniell hH).unique h hH ξ.simple_exists)⟩

theorem integral_iff_admissible_daniell (hH : ξ.Predictable H) :
    ξ.IsIntegral H I ↔ ξ.admissible H ∧ ξ.Daniell H I :=
  ⟨fun h => ⟨h.1, h.daniell hH⟩, fun h => (integral_iff_daniell hH h.1).mpr h.2⟩

end Noise

end LevyIntegration
