module

public import LevyIntegration.Fubini.Gaussian

@[expose] public section

/-! # Parameter integration before or after spatial coloring -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

variable {κ : Space d → ℝ}

theorem JointPredictable.color (hp : ξ.JointPredictable H) (hk : Measurable κ) :
    ξ.JointPredictable (fun a => LevyIntegration.color κ (H a)) := by
  constructor
  · have h : Measurable (fun p : (α × ST d × Ω) × Space d =>
        H p.1.1 ((p.1.2.1.1,p.2),p.1.2.2) * κ (p.1.2.1.2 - p.2)) :=
      (hp.measurable.comp (measurable_fst.fst.prodMk
        ((measurable_fst.snd.fst.fst.prodMk measurable_snd).prodMk
          measurable_fst.snd.snd))).mul
          (hk.comp (measurable_fst.snd.fst.snd.sub measurable_snd))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  · let _ : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
    have h := hp.predictable
    rw [← BorelSpace.measurable_eq (α := Space d)] at h ⊢
    have hm : Measurable (fun p : (α × (ℝ≥0 × Ω) × Space d) × Space d =>
        H p.1.1 (((p.1.2.1.1 : ℝ),p.2),p.1.2.1.2) * κ (p.1.2.2 - p.2)) :=
      (h.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.fst.prodMk measurable_snd))).mul
        (hk.comp (measurable_fst.snd.snd.sub measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable

variable [SFinite ρ]

/-- Pointwise absolute integrability of the kernel product, only at
almost every output point. -/
def ColorExchange (κ : Space d → ℝ) (H : α → Field d Ω)
    (ρ : Measure α) (P : Measure Ω) : Prop :=
  ∀ᵐ z ∂(base d).prod P, Integrable (fun p : α × Space d =>
    H p.1 ((z.1.1,p.2),z.2) * κ (z.1.2 - p.2)) (ρ.prod volume)

theorem ColorExchange.swap (hc : ColorExchange κ H ρ P) :
    Convolvable κ (fun z => ∫ a, H a z ∂ρ) P ∧
    color κ (fun z => ∫ a, H a z ∂ρ) =ᵐ[(base d).prod P]
      (fun z => ∫ a, color κ (H a) z ∂ρ) := by
  constructor
  · filter_upwards [hc] with z hz
    simpa only [integral_mul_const] using hz.integral_prod_right
  · filter_upwards [hc] with z hz
    let f (a : α) (x : Space d) := H a ((z.1.1,x),z.2) * κ (z.1.2 - x)
    simpa only [color,spatial,f,integral_mul_const] using
      (integral_integral_swap (f := f) hz).symm

/-- Exchange a parameter integral with the Gaussian integral after a
spatial convolution, keeping the physical field in the conclusion. -/
theorem GaussianWhite.colored_fubini (W : ξ.GaussianWhite) (hp : ξ.JointPredictable H)
    (hk : Measurable κ) (hc : ∀ a, Convolvable κ (H a) P)
    (hs : ColorExchange κ H ρ P)
    (hm : ∀ a, MemLp (color κ (H a)) 2 ((base d).prod P))
    (hi : Integrable (fun a => (eLpNorm (color κ (H a)) 2 ((base d).prod P)).toReal) ρ) :
    ∃ I : α → Ω → ℝ, Measurable (uncurry I) ∧
      (∀ a, W.ColoredIntegral κ (H a) (I a)) ∧
      (∀ᵐ ω ∂P, Integrable (fun a => I a ω) ρ) ∧
      W.ColoredIntegral κ (fun z => ∫ a, H a z ∂ρ) (fun ω => ∫ a, I a ω ∂ρ) := by
  have := ξ.isProbability
  obtain ⟨I,hI,he,hu,_,_,f,hf,hg⟩ := W.fubini (hp.color hk) hm hi
  refine ⟨I,hI,fun a => (W.colored_iff ⟨hk,hp.section_predictable a,hc a,
    (fieldEnergy_ne_top_iff (he a).1.measurable).mpr (hm a)⟩).mpr (he a),hu,?_⟩
  have hx := hs.swap.2.trans hf
  have ht := (hp.integral (ρ := ρ)).color hk
  exact (W.colored_iff ⟨hk,hp.integral,hs.swap.1,
    (fieldEnergy_ne_top_iff ht.measurable).mpr ((Lp.memLp f.val).ae_eq hx.symm)⟩).mpr
    ⟨ht,f,hx,hg⟩

end LevyIntegration.Noise
