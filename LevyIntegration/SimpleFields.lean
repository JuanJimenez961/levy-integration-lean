module

public import LevyIntegration.BasicTheory
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section

/-!
# Simple predictable fields

We approximate the value of the field by a finite set of real numbers
containing zero, then restrict the result to a deterministic set of finite
space-time measure. The error bound holds at every point.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {F G H : Field d Ω}

def SimpleField (ξ : Noise d P) (F : Field d Ω) : Prop :=
  ξ.Predictable F ∧ (range F).Finite ∧
    ∃ D : Set (ST d), MeasurableSet D ∧ base d D ≠ ∞ ∧
      ∀ z : ST d × Ω, z.1 ∉ D → F z = 0

theorem SimpleField.sub (hF : ξ.SimpleField F) (hG : ξ.SimpleField G) :
    ξ.SimpleField (F - G) := by
  obtain ⟨hf, rf, D, hD, mD, zD⟩ := hF
  obtain ⟨hg, rg, E, hE, mE, zE⟩ := hG
  refine ⟨hf.sub hg, ?_, D ∪ E, hD.union hE, ?_, ?_⟩
  · refine (Set.Finite.image2 (· - ·) rf rg).subset ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨F z, mem_range_self z, G z, mem_range_self z, rfl⟩
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨mD, mE⟩) (measure_union_le D E)
  · intro z hz
    rw [Pi.sub_apply, zD z (fun h => hz (Or.inl h)), zE z (fun h => hz (Or.inr h)), sub_zero]

/-- The characteristic is bounded on the finite range and vanishes off D. -/
theorem SimpleField.admissible (hF : ξ.SimpleField F) : ξ.admissible F := by
  obtain ⟨_, rf, D, hD, mD, zD⟩ := hF
  let C := rf.toFinset.sup ξ.characteristic
  have hc : C ≠ ∞ := ne_of_lt ((Finset.sup_lt_iff bot_lt_top).mpr
    fun v _ => lt_top_iff_ne_top.mpr (ξ.characteristic_finite v))
  refine ae_of_all _ fun ω => ne_top_of_le_ne_top (ENNReal.mul_ne_top hc mD) ?_
  rw [← lintegral_indicator_const hD C]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases hy : y ∈ D
  · rw [indicator_of_mem hy]
    exact Finset.le_sup (rf.mem_toFinset.mpr (mem_range_self (y,ω)))
  · rw [indicator_of_notMem hy, zD (y,ω) hy, ξ.characteristic_zero]

private theorem predictable_restrict (hH : ξ.Predictable H) {D : Set (ST d)}
    (hD : MeasurableSet D) : ξ.Predictable ((Prod.fst ⁻¹' D).indicator H) := by
  refine ⟨hH.measurable.indicator (hD.preimage measurable_fst), ?_⟩
  have hp := hH.predictable
  rw [← BorelSpace.measurable_eq] at hp ⊢
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × Space d => (z.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
  exact hp.indicator (hD.preimage (ht.prodMk measurable_snd))

/-- Finite-valued approximation with pointwise convergence and a uniform
bound on the error by the absolute value of the original field. -/
theorem simple_approximation (ξ : Noise d P) {H : Field d Ω} (hH : ξ.Predictable H) :
    ∃ S : ℕ → Field d Ω, (∀ n, ξ.SimpleField (S n)) ∧
      (∀ n z, |H z - S n z| ≤ |H z|) ∧
      (∀ z, Tendsto (fun n => S n z) atTop (𝓝 (H z))) := by
  let r := SimpleFunc.approxOn (id : ℝ → ℝ) measurable_id univ 0 (mem_univ _)
  let D := spanningSets (base d)
  let S : ℕ → Field d Ω := fun n => (Prod.fst ⁻¹' D n).indicator (r n ∘ H)
  have hin (n : ℕ) (z : ST d × Ω) (hz : z.1 ∈ D n) : S n z = r n (H z) :=
    indicator_of_mem (show z ∈ Prod.fst ⁻¹' D n from hz) (r n ∘ H)
  have hout (n : ℕ) (z : ST d × Ω) (hz : z.1 ∉ D n) : S n z = 0 :=
    indicator_of_notMem (show z ∉ Prod.fst ⁻¹' D n from hz) (r n ∘ H)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro n
    have hD : MeasurableSet (D n) := measurableSet_spanningSets _ n
    refine ⟨predictable_restrict (hH.comp (r n).measurable) hD, ?_, D n, hD,
      (measure_spanningSets_lt_top _ n).ne, hout n⟩
    refine ((r n).finite_range.insert 0).subset ?_
    rintro _ ⟨z, rfl⟩
    by_cases hz : z.1 ∈ D n
    · rw [hin n z hz]
      exact mem_insert_of_mem _ (mem_range_self (H z))
    · rw [hout n z hz]
      exact mem_insert _ _
  · intro n z
    by_cases hz : z.1 ∈ D n
    · rw [hin n z hz, abs_sub_comm]
      have h := SimpleFunc.nnNorm_approxOn_le (f := (id : ℝ → ℝ)) measurable_id
        (mem_univ (0:ℝ)) (H z) n
      simpa only [id_eq, sub_zero, coe_nnNorm, Real.norm_eq_abs] using
        (NNReal.coe_le_coe.mpr h)
    · rw [hout n z hz, sub_zero]
  · intro z
    have h : Tendsto (fun n => r n (H z)) atTop (𝓝 (H z)) :=
      SimpleFunc.tendsto_approxOn (f := (id : ℝ → ℝ)) measurable_id
        (mem_univ (0:ℝ)) (x := H z) (by simp)
    apply h.congr'
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show z.1 ∈ ⋃ i, D i by
      rw [show (⋃ i, D i) = univ from iUnion_spanningSets (base d)]
      exact mem_univ _)
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (hin n z (spanningSets_mono hn hi)).symm


/-- Sequential Daniell approximation. Every sequence of simple fields
dominated by the approximation errors has integrals tending to zero in
probability. The integrals of the approximants converge to I. -/
def Daniell (ξ : Noise d P) (H : Field d Ω) (I : Ω → ℝ) : Prop :=
  ∃ S : ℕ → Field d Ω, (∀ j, ξ.SimpleField (S j)) ∧
    (∀ (F : ℕ → Field d Ω) (J : ℕ → Ω → ℝ), (∀ j, ξ.SimpleField (F j)) →
      (∀ j z, |F j z| ≤ |H z - S j z|) → (∀ j, ξ.IsIntegral (F j) (J j)) →
        TendstoInMeasure P J atTop (fun _ => 0)) ∧
    ∃ K : ℕ → Ω → ℝ, (∀ j, ξ.IsIntegral (S j) (K j)) ∧ TendstoInMeasure P K atTop I

/-- Split half the difference on the predictable set where the first
approximation has the larger error and on its complement. -/
private theorem split_half {S T : Field d Ω} (hH : ξ.Predictable H)
    (hS : ξ.SimpleField S) (hT : ξ.SimpleField T) :
    ∃ F G : Field d Ω, ξ.SimpleField F ∧ ξ.SimpleField G ∧
      (∀ z, |F z| ≤ |H z - S z|) ∧ (∀ z, |G z| ≤ |H z - T z|) ∧
      (F-G) - (G-F) = S-T := by
  let U : Field d Ω := fun z => (S z - T z) / 2
  have hU : ξ.SimpleField U := by
    obtain ⟨hp, hr, D, hD, hfin, hz⟩ := hS.sub hT
    refine ⟨hp.comp (f := fun x => x / 2) (measurable_id.div_const _),
      (hr.image (fun x => x / 2)).subset ?_, D, hD, hfin, ?_⟩
    · rintro _ ⟨z,rfl⟩
      exact ⟨(S-T) z, mem_range_self _, rfl⟩
    · intro z h
      change (S-T) z / 2 = 0
      rw [hz z h, zero_div]
  let F : Field d Ω := fun z => if |H z - T z| ≤ |H z - S z| then U z else 0
  have hF : ξ.SimpleField F := by
    obtain ⟨hp, hr, D, hD, hfin, hz⟩ := hU
    refine ⟨⟨?_, ?_⟩, (hr.insert 0).subset ?_, D, hD, hfin, ?_⟩
    · exact Measurable.ite (measurableSet_le
        (continuous_abs.measurable.comp (hH.measurable.sub hT.1.measurable))
        (continuous_abs.measurable.comp (hH.measurable.sub hS.1.measurable)))
        hp.measurable measurable_const
    · exact Measurable.ite (measurableSet_le
        (continuous_abs.measurable.comp (hH.predictable.sub hT.1.predictable))
        (continuous_abs.measurable.comp (hH.predictable.sub hS.1.predictable)))
        hp.predictable measurable_const
    · rintro _ ⟨z,rfl⟩
      unfold F
      split
      · exact mem_insert_of_mem _ (mem_range_self _)
      · exact mem_insert _ _
    · intro z h
      simp [F, hz z h]
  have ht (z : ST d × Ω) : |S z - T z| ≤ |H z - S z| + |H z - T z| := by
    rw [abs_sub_comm (H z) (S z)]
    exact abs_sub_le _ _ _
  refine ⟨F, F-U, hF, hF.sub hU, ?_, ?_, ?_⟩
  · intro z
    unfold F U
    split
    · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [ht z]
    · simp
  · intro z
    rw [Pi.sub_apply]
    unfold F U
    split
    · simp
    · rw [zero_sub, abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [ht z]
  · funext z
    simp only [Pi.sub_apply, U]
    ring

/-- The limit does not depend on the choice of simple predictable fields. -/
theorem Daniell.unique {I J : Ω → ℝ} (hI : ξ.Daniell H I) (hJ : ξ.Daniell H J)
    (hH : ξ.Predictable H) (ex : ∀ F, ξ.SimpleField F → ∃ X, ξ.IsIntegral F X) :
    I =ᵐ[P] J := by
  obtain ⟨S,hS,herrS,K,hK,hKI⟩ := hI
  obtain ⟨T,hT,herrT,L,hL,hLJ⟩ := hJ
  choose F G hF hG hf hg heq using fun j => split_half hH (hS j) (hT j)
  choose X hX using fun j => ex (F j) (hF j)
  choose Y hY using fun j => ex (G j) (hG j)
  have hx := herrS F X hF hf hX
  have hy := herrT G Y hG hg hY
  have ht := tendstoInMeasure_sub_real (tendstoInMeasure_sub_real hx hy)
    (tendstoInMeasure_sub_real hy hx)
  have he (j : ℕ) : (fun ω => X j ω - Y j ω - (Y j ω - X j ω)) =ᵐ[P]
      (fun ω => K j ω - L j ω) := by
    have h₁ := ξ.linear (hF j).1 (hG j).1 (hX j) (hY j)
    have h₂ := ξ.linear (hG j).1 (hF j).1 (hY j) (hX j)
    have h := ξ.linear ((hF j).sub (hG j)).1 ((hG j).sub (hF j)).1 h₁ h₂
    rw [heq j] at h
    exact tendstoInMeasure_ae_unique h.2 (ξ.linear (hS j).1 (hT j).1 (hK j) (hL j)).2
  rw [sub_self] at ht
  have hz := tendstoInMeasure_ae_unique (tendstoInMeasure_sub_real hKI hLJ)
    (ht.congr he (Filter.EventuallyEq.refl _ _))
  filter_upwards [hz] with ω hω
  exact sub_eq_zero.mp hω

end LevyIntegration.Noise
