module

public import LevyIntegration.KernelFubini.Bounded
public import LevyIntegration.KernelFubini.Exchange
public import LevyIntegration.Fubini.Envelope

@[expose] public section

/-! # Large jumps under pathwise sample integrability -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}

namespace KernelModel

variable {B : ξ.KernelModel}
variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α} {V : α → Field d Ω}

open Fubini
variable {w : α → ℝ}

theorem sample_exchange [SFinite ρ] (hp : ξ.JointPredictable V) (hw : Integrable w ρ)
    (hb : ∀ a q, |V a q| ≤ |w a|) (hr : ξ.RealPredictable R)
    (hi : ∀ᵐ ω ∂P, Integrable (R ω) (ξ.N ω)) :
    ∃ L : α → Ω → ℝ, Measurable (uncurry L) ∧
      (∀ a, L a =ᵐ[P] fun ω => ∫ z, scaleMark (V a) R ω z ∂ξ.N ω) ∧
      (∀ᵐ ω ∂P, Integrable (fun a => L a ω) ρ) ∧
      (fun ω => ∫ a, L a ω ∂ρ) =ᵐ[P]
        fun ω => ∫ z, scaleMark (fun q => ∫ a, V a q ∂ρ) R ω z ∂ξ.N ω := by
  have hm := hp.scaleMark hr
  obtain ⟨L,hL,he⟩ := hm.sample
  have hall : ∀ᵐ ω ∂P, (∀ a, L a ω = ∫ z, scaleMark (V a) R ω z ∂ξ.N ω) ∧
      Integrable (fun a => L a ω) ρ ∧
      (∫ a, L a ω ∂ρ) = ∫ z, scaleMark (fun q => ∫ a, V a q ∂ρ) R ω z ∂ξ.N ω := by
    filter_upwards [hi,he,ξ.ae_simpleSample] with ω hω heq hN
    have := hN.sigmaFinite
    have hk : Measurable (uncurry fun a => scaleMark (V a) R ω) :=
      hm.measurable.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    obtain ⟨hs,ht⟩ := l1_envelope hw hω hk (by
      intro a z
      simp only [scaleMark,abs_mul]
      exact mul_le_mul_of_nonneg_right (hb a _) (abs_nonneg _))
    have e (a) := heq a (hs a)
    refine ⟨e,ht.integral_prod_left.congr (ae_of_all _ fun a => (e a).symm),?_⟩
    simp_rw [e]
    rw [← integral_scaleMark]
    exact integral_integral_swap ht
  exact ⟨L,hL,fun a => hall.mono fun _ h => h.1 a,hall.mono fun _ h => h.2.1,
    hall.mono fun _ h => h.2.2⟩

theorem drift_prod (hp : ξ.JointPredictable V) (hw : Integrable w ρ)
    (hb : ∀ a q, |V a q| ≤ |w a|) (ha : B.Admissible 1) :
    ∀ᵐ ω ∂P, Integrable (fun p : α × ST d => B.b (p.2,ω)*V p.1 (p.2,ω)) (ρ.prod (base d)) := by
  filter_upwards [(B.admissible_one.mp ha).1] with ω hω
  have hm : Measurable (uncurry fun a y => B.b (y,ω)*V a (y,ω)) :=
    (hp.mul_left B.drift_pred).measurable.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  refine (l1_envelope hw hω hm ?_).2
  intro a y
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb a _) (abs_nonneg _)

theorem integral_bound (hp : ξ.JointPredictable V) (hw : Integrable w ρ)
    (hb : ∀ a q, |V a q| ≤ |w a|) (q : ST d × Ω) :
    |∫ a, V a q ∂ρ| ≤ |∫ a, |w a| ∂ρ| := by
  have hm : Measurable (fun a => V a q) := hp.measurable.comp measurable_prodMk_right
  have hi := hw.abs.mono' hm.aestronglyMeasurable (ae_of_all _ fun a => hb a q)
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm hw.abs
    (fun a => hb a q)).trans (le_abs_self _))

end KernelModel
end LevyIntegration.Noise
