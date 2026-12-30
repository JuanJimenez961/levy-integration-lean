module

public import LevyIntegration.Marked.Cutoff
public import LevyIntegration.Future.Counts
import all LevyIntegration.CanonicalBase

@[expose] public section

/-! # Deterministic Poisson marks and future measurability -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}
variable {g : Mark d → ℝ} {s : ℝ≥0}

theorem deterministic_mark (ξ : Noise d P) (hg : Measurable g) :
    ξ.RealPredictable (fun _ => g) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have ht : Measurable (fun z : ((ℝ≥0 × Ω) × Space d) × ℝ => (z.1.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst.fst)
  refine ⟨hg.comp measurable_snd,?_⟩
  rw [← BorelSpace.measurable_eq (α := Space d),← BorelSpace.measurable_eq (α := ℝ)]
  exact hg.comp ((ht.prodMk measurable_fst.snd).prodMk measurable_snd)

def markApprox (ξ : Noise d P) (g : Mark d → ℝ) (n : ℕ) (ω : Ω) :=
  (∫ a, above n (g a) ∂ξ.N ω) - ∫ a, χ (above n (g a)) ∂ξ.intensity

theorem MarkedJump.cutoff (hi : ξ.MarkedJump (fun _ => g) I) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => ξ.markApprox g (k n) ω) atTop (𝓝 (I ω)) := by
  obtain ⟨k,hk,ht⟩ := hi.small.limit.exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  have hs := hi.small.predictable.retained_integrable (hi.small.finite.mono fun ω h =>
    ne_top_of_le_ne_top h (lintegral_mono fun _ => cutSquare_le _))
  filter_upwards [ht,hi.predictable.retained_integrable hi.finite,hs] with ω h hu hv
  have he (n) : ξ.markApprox g n ω =
      ξ.largeSum (fun _ => g) ω + ξ.centered (retain (clipped (fun _ => g)) n) ω := by
    have hj : (fun a => above n (g a)) =
        retain (fun _ : Ω => g) 0 ω + retain (clipped (fun _ => g)) n ω :=
      (congrFun (retain_clipped (fun _ : Ω => g) n) ω).symm
    have he : (fun a => χ (above n (g a))) = retain (clipped (fun _ : Ω => g)) n ω :=
      funext fun _ => (split_retain _ _).2
    unfold markApprox centered
    rw [he,hj,integral_add' (hu 0) (hv n),add_sub_assoc]
    rfl
  simp only [he]
  simpa only [Pi.sub_apply,add_sub_cancel] using (h.const_add (ξ.largeSum (fun _ => g) ω))

theorem MarkedJump.approx_measurable (hi : ξ.MarkedJump (fun _ => g) I) (hg : Measurable g)
    (hs : ∀ a, 0 < markTime a → markTime a ≤ (s:ℝ) → g a = 0) (n : ℕ) :
    Measurable[ξ.futurePoints s] (ξ.markApprox g n) := by
  have hu := (hi.predictable.retained_integrable hi.finite).mono fun _ h => h n
  have h := ξ.future_sample (s := s) ((measurable_above n).comp hg)
    (fun a ha hb => by simp [hs a ha hb,above]) hu
  exact h.sub_const (∫ a, χ (above n (g a)) ∂ξ.intensity)

theorem MarkedJump.future_measurable (hi : ξ.MarkedJump (fun _ => g) I) (hg : Measurable g)
    (hs : ∀ a, 0 < markTime a → markTime a ≤ (s:ℝ) → g a = 0) :
    Measurable[ξ.futurePoints s] I := by
  obtain ⟨k,_,hk⟩ := hi.cutoff
  exact futurePoints_limit (fun n => hi.approx_measurable hg hs (k n)) hk

end LevyIntegration.Noise
