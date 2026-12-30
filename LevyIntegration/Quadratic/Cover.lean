module

public import LevyIntegration.Quadratic.Martingale
import all LevyIntegration.Canonical

@[expose] public section

/-! # Localization and uniform convergence of time primitives -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}

theorem qsum_congr {X Y : ℝ → ℝ} (hT : 0 < T) (h : EqOn X Y (Icc 0 T))
    (n : ℕ) {r : ℕ} (hr : r ≤ n+1) : qsum T X n r = qsum T Y n r := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hil := (Finset.mem_range.mp hi).trans_le hr
  rw [delta,delta,h (itoNode_mem hT (show i+1 ≤ n+1 from hil)),h (itoNode_mem hT hil.le)]

theorem prefixError_congr {X Y A B : ℝ → ℝ} (hT : 0 < T)
    (h : EqOn X Y (Icc 0 T)) (ha : EqOn A B (Icc 0 T)) (n : ℕ) :
    prefixError T X A n = prefixError T Y B n := by
  unfold prefixError
  congr 1
  apply Finset.sup_congr rfl
  intro r hr
  have hu := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  rw [qsum_congr hT h n hu,ha (itoNode_mem hT hu)]

theorem gridVariation_of_cover [IsProbabilityMeasure P] {X A : Ω → ℝ → ℝ}
    {E : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (E n)) (hc : ∀ᵐ ω ∂P, ∃ n, ω ∈ E n)
    (hT : 0 < T) (h : ∀ n, ∃ Y B, GridVariation P T Y B ∧
      ∀ᵐ ω ∂P.restrict (E n), EqOn (X ω) (Y ω) (Icc 0 T) ∧ EqOn (A ω) (B ω) (Icc 0 T)) :
    GridVariation P T X A := by
  apply patch_limit_given hm hc
  intro n
  obtain ⟨Y,B,hY,he⟩ := h n
  exact (restrict_limit hY (E n)).congr (fun i =>
    he.mono fun _ hω => (prefixError_congr hT hω.1 hω.2 i).symm) EventuallyEq.rfl

/-- Uniformity in the integration set follows from L¹ convergence on a
common envelope. No measurability in the set parameter is necessary. -/
theorem primitive_uniform {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {F : ℕ → α → ℝ} {S : ℝ → Set α}
    (hs : ∀ t ∈ Icc 0 T, S t ⊆ S T)
    (hf : IntegrableOn f (S T) μ) (hm : ∀ n, AEStronglyMeasurable (F n) (μ.restrict (S T)))
    (hb : ∀ n x, |F n x - f x| ≤ |f x|)
    (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    TendstoUniformlyOn (fun n t => ∫ x in S t, F n x ∂μ) (fun t => ∫ x in S t, f x ∂μ)
      atTop (Icc 0 T) := by
  have hd (n) : IntegrableOn (fun x => F n x - f x) (S T) μ :=
    hf.norm.mono' ((hm n).sub hf.aestronglyMeasurable)
      (ae_of_all _ fun x => hb n x)
  have hi (n) : IntegrableOn (F n) (S T) μ := by
    simpa only [Pi.sub_def,Pi.add_def,sub_add_cancel] using (hd n).add hf
  have he : Tendsto (fun n => ∫ x in S T, ‖F n x - f x‖ ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ.restrict (S T)) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => (hd n).norm.aestronglyMeasurable) hf.norm ?_ ?_
    · exact fun n => ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs,abs_abs] using hb n x
    · exact ae_of_all _ fun x => by simpa using ((ht x).sub_const (f x)).norm
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [he.eventually_lt_const hε] with n hn
  intro t htm
  rw [dist_comm,dist_eq_norm,← integral_sub ((hi n).mono_set (hs t htm))
    (hf.mono_set (hs t htm))]
  refine (norm_integral_le_integral_norm _).trans_lt (lt_of_le_of_lt ?_ hn)
  exact integral_mono_measure (Measure.restrict_mono_set μ (hs t htm))
    (ae_of_all _ fun _ => norm_nonneg _) (hd n).norm

end LevyIntegration.Ito
