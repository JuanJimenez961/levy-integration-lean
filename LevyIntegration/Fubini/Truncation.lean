module

public import LevyIntegration.Fubini.Split
public import LevyIntegration.Fubini.Large

@[expose] public section

/-! # A fixed mark truncation for parameter integrals -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

variable {K D : Field d Ω} {F L : MarkField d Ω} {I : Ω → ℝ}
variable {r : ℝ → ℝ}

/-- The integrand against a fixed function of the original jump. -/
def markWith (r : ℝ → ℝ) (K : Field d Ω) : MarkField d Ω :=
  fun ω z => K (z.1,ω) * r z.2

/-- Mean coefficient after changing from the cutoff at one to `r`. -/
def changedDrift (ξ : Noise d P) (r : ℝ → ℝ) : ℝ :=
  ξ.b + ∫ z, r z - χ z ∂ξ.ν

@[simp] theorem changedDrift_cutoff (ξ : Noise d P) : ξ.changedDrift χ = ξ.b := by
  simp [changedDrift]

theorem JointPredictable.markWith (hp : ξ.JointPredictable H) (hr : Measurable r) :
    ξ.JointMarked (fun a => Noise.markWith r (H a)) := by
  refine ⟨(hp.measurable.comp (measurable_fst.prodMk
    (measurable_snd.snd.fst.prodMk measurable_snd.fst))).mul (hr.comp measurable_snd.snd.snd),
    ?_⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have h := hp.predictable
  rw [← BorelSpace.measurable_eq (α := Space d)] at h ⊢
  rw [← BorelSpace.measurable_eq (α := ℝ)]
  have hm : Measurable (fun q : α × ((ℝ≥0 × Ω) × Space d) × ℝ =>
      H q.1 (((q.2.1.1.1 : ℝ),q.2.1.2),q.2.1.1.2) * r q.2.2) :=
    (h.comp (measurable_fst.prodMk measurable_snd.fst)).mul (hr.comp measurable_snd.snd)
  exact hm

theorem Predictable.markWith (hp : ξ.Predictable K) (hr : Measurable r) :
    ξ.RealPredictable (Noise.markWith r K) := by
  have h : ξ.JointPredictable (fun _ : Unit => K) :=
    ⟨hp.measurable.comp measurable_snd,hp.predictable.comp measurable_snd⟩
  exact (h.markWith hr).section_predictable ()

theorem changedDrift_eq (hc : Integrable (fun z => r z - χ z) ξ.ν) (x : ℝ) :
    ξ.drift x = ξ.changedDrift r * x + ∫ z, χ (x*z) - x * r z ∂ξ.ν := by
  have he : (fun z => χ (x*z) - x * r z) =
      (fun z => (χ (x*z) - x * χ z) - x * (r z - χ z)) := by
    funext z
    ring
  rw [he,integral_sub (ξ.drift_integrable x) (hc.const_mul x),integral_const_mul,
    drift,changedDrift]
  ring

/-- The compensated part is weighted by `r`, the uncompensated part by
`id - r`. Choosing `r = χ` requires no extra moment of the Lévy measure. -/
theorem integral_of_truncation (hp : ξ.Predictable K) (hr : Measurable r)
    (hc : Integrable (fun z => r z - χ z) ξ.ν)
    (hf : MemLp (uncurry (markWith r K)) 2 (P.prod ξ.intensity))
    (hl : Integrable (uncurry (markWith (id-r) K)) (P.prod ξ.intensity))
    (hd : ∀ᵐ ω ∂P, Integrable (fun y => ξ.changedDrift r * K (y,ω)) (base d))
    (hi : ξ.CompensatedL2 (markWith r K) I) :
    ξ.IsIntegral K (fun ω => (∫ y, ξ.changedDrift r * K (y,ω) ∂base d) +
      (∫ z, markWith (id-r) K ω z ∂ξ.N ω) + I ω) := by
  refine integral_of_split (D := ξ.changedDrift r • K) hp (hp.markWith hr) ?_ hf hl ?_ hi
  · funext ω z
    simp only [jump,markWith,Pi.add_apply,Pi.sub_apply,id_eq]
    ring
  · filter_upwards [hd] with ω hω
    exact ⟨hω,ae_of_all _ fun y => changedDrift_eq hc (K (y,ω))⟩

omit m in
theorem markWith_integral (ρ : Measure α) (H : α → Field d Ω) (r : ℝ → ℝ) :
    (fun ω z => ∫ a, markWith r (H a) ω z ∂ρ) =
      markWith r (fun p => ∫ a, H a p ∂ρ) := by
  funext ω z
  simp only [markWith,integral_mul_const]

end LevyIntegration.Noise
