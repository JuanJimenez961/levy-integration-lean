module

public import LevyIntegration.Kernel.Reweight

@[expose] public section

/-! # Predictable normalization of arbitrary locally finite mark kernels -/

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

theorem rate_predictable (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    Measurable[ξ.F.predictable.prod (borel (Space d))]
      (fun a : (ℝ≥0 × Ω) × Space d => B.rate (((a.1.1 : ℝ),a.2),a.1.2)
        (H (((a.1.1 : ℝ),a.2),a.1.2))) := by
  let _ := ξ.sigmaFinite
  have hr := (B.mark_pred.scaleMark hp).predictable
  rw [← BorelSpace.measurable_eq (α := ℝ)] at hr
  let : MeasurableSpace ((ℝ≥0 × Ω) × Space d) := ξ.F.predictable.prod (borel (Space d))
  exact (((B.drift_predictable hp).predictable.eNorm.add
    (cutSquare_meas.comp hr).lintegral_prod_right').add
    (markSquare_meas.comp (B.diffusion_pred.mul hp).predictable))

private theorem pred_find (B : ξ.KernelModel) (u : ℕ → ℝ)
    (h : ∀ q, ∃ n, B.rate q (u n) ≤ 1) :
    Measurable[ξ.F.predictable.prod (borel (Space d))]
      (fun a : (ℝ≥0 × Ω) × Space d => Nat.find (h (((a.1.1 : ℝ),a.2),a.1.2))) := by
  let f := fun a : (ℝ≥0 × Ω) × Space d => (((a.1.1 : ℝ),a.2),a.1.2)
  refine measurable_find (p := fun a n => B.rate (f a) (u n) ≤ 1) (fun a => h (f a)) ?_
  intro n
  have hr := B.rate_predictable (H := fun _ => u n) ⟨measurable_const,measurable_const⟩
  exact measurableSet_le hr measurable_const

theorem exists_normalizer (B : ξ.KernelModel) :
    ∃ c : Field d Ω, ξ.Predictable c ∧ ∀ q, 0 < c q ∧ c q ≤ 1 ∧ B.rate q (c q) ≤ 1 := by
  let u := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hp (n) : ξ.Predictable (fun _ => u n) := ⟨measurable_const,measurable_const⟩
  have hb (n) : u n ≤ 1 := by
    unfold u
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  have hu (n) : 0 < u n := by unfold u; positivity
  have h (q) : ∃ n, B.rate q (u n) ≤ 1 := by
    have ht := B.rate_at_zero q (u := u) (b := 1)
      (fun n => by rw [abs_of_pos (hu n),abs_one]; exact hb n)
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
    exact ⟨n,le_of_lt hn⟩
  have hm : Measurable u := measurable_of_countable _
  refine ⟨fun q => u (Nat.find (h q)),⟨?_,?_⟩,fun q => ⟨hu _,hb _,Nat.find_spec (h q)⟩⟩
  · exact hm.comp (measurable_find h fun n =>
      measurableSet_le (B.rate_meas (hp n)) measurable_const)
  · exact hm.comp (B.pred_find u h)

/-- A strictly positive predictable change of scale bounded by one. -/
def normalizer (B : ξ.KernelModel) : Field d Ω := B.exists_normalizer.choose

theorem normalizer_pred (B : ξ.KernelModel) : ξ.Predictable B.normalizer :=
  B.exists_normalizer.choose_spec.1

theorem normalizer_pos (B : ξ.KernelModel) (q : ST d × Ω) : 0 < B.normalizer q :=
  (B.exists_normalizer.choose_spec.2 q).1

theorem normalizer_le (B : ξ.KernelModel) (q : ST d × Ω) : B.normalizer q ≤ 1 :=
  (B.exists_normalizer.choose_spec.2 q).2.1

def normalized (B : ξ.KernelModel) := B.weighted B.normalizer_pred

theorem normalized_finite (B : ξ.KernelModel) : B.normalized.FiniteWindows := by
  apply finiteWindows_of_bound _ ENNReal.one_ne_top
  intro q
  rw [normalized,weighted_rate,one_mul]
  exact (B.exists_normalizer.choose_spec.2 q).2.2

/-- A regular Daniell rule available without any assumption on rates on windows. -/
def normalizedRule (B : ξ.KernelModel) := B.normalized.rule B.normalized_finite

theorem normalized_regular (B : ξ.KernelModel) : B.normalizedRule.Regular :=
  B.normalized.regular B.normalized_finite

theorem cancel_normalizer (B : ξ.KernelModel) (H : Field d Ω) :
    H / B.normalizer * B.normalizer = H := by
  funext q
  exact div_mul_cancel₀ _ (B.normalizer_pos q).ne'

theorem cancel_normalizer' (B : ξ.KernelModel) (H : Field d Ω) :
    H * B.normalizer / B.normalizer = H := by
  funext q
  exact mul_div_cancel_right₀ _ (B.normalizer_pos q).ne'

theorem normalized_mass (B : ξ.KernelModel) (H : Field d Ω) :
    B.normalized.mass (H/B.normalizer) = B.mass H := by
  rw [normalized,weighted_mass,cancel_normalizer]

theorem normalized_criterion (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    B.normalizedRule.DaniellIntegrable (H/B.normalizer) ↔ B.Admissible H := by
  rw [normalizedRule,B.normalized.daniell_integrable_iff _ (hp.div B.normalizer_pred),
    Admissible,normalized_mass]
  rfl

theorem normalized_integral (B : ξ.KernelModel) :
    B.normalizedRule.Integral (H/B.normalizer) I ↔ B.IsIntegral H I := by
  have hu (hp : ξ.Predictable (H/B.normalizer)) :
      B.normalizedRule.Extension (H/B.normalizer) I ↔ B.IsIntegral H I := by
    rw [normalizedRule,B.normalized.extension_iff _ hp,normalized,
      weighted_integral _ _ hp,cancel_normalizer]
  exact ⟨fun h => (hu h.1).mp h.2,fun hi => ⟨hi.predictable.div B.normalizer_pred,
    (hu (hi.predictable.div B.normalizer_pred)).mpr hi⟩⟩

theorem normalized_process (B : ξ.KernelModel) :
    B.normalizedRule.IsProcess (H/B.normalizer) X ↔ B.IsProcess H X := by
  have hu (hp : ξ.Predictable (H/B.normalizer)) :
      B.normalizedRule.IsProcess (H/B.normalizer) X ↔ B.IsProcess H X := by
    rw [normalizedRule,B.normalized.process_iff,normalized,
      weighted_process _ _ hp,cancel_normalizer]
  exact ⟨fun h => (hu h.predictable).mp h,fun hx =>
    (hu (hx.predictable.div B.normalizer_pred)).mpr hx⟩

end KernelModel
end LevyIntegration.Noise
