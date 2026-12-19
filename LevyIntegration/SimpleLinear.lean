module

public import LevyIntegration.CharacteristicDCT
public import LevyIntegration.SimpleFields

@[expose] public section

/-!
# Real linearity on simple predictable fields

Subtraction gives addition and integer scaling. For rational scaling,
multiply the proposed identity by the denominator and use uniqueness of
the limit in probability. Approximation by rationals then suffices for
real scaling by dominated convergence of the characteristics.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {S T : Field d Ω} {I J : Ω → ℝ}

theorem Predictable.smul (hS : ξ.Predictable S) (c : ℝ) : ξ.Predictable (c • S) :=
  hS.comp (f := fun x => c*x) (measurable_const.mul measurable_id)

theorem Predictable.add (hS : ξ.Predictable S) (hT : ξ.Predictable T) :
    ξ.Predictable (S+T) :=
  ⟨hS.measurable.add hT.measurable, hS.predictable.add hT.predictable⟩

theorem SimpleField.smul (hS : ξ.SimpleField S) (c : ℝ) : ξ.SimpleField (c • S) := by
  obtain ⟨hS, hr, D, hD, hf, hz⟩ := hS
  refine ⟨hS.smul c, ?_, D, hD, hf, ?_⟩
  · refine (hr.image (fun x => c*x)).subset ?_
    rintro _ ⟨z,rfl⟩
    exact ⟨S z, mem_range_self _, rfl⟩
  · intro z h
    rw [Pi.smul_apply, hz z h, smul_zero]

theorem simpleField_zero (ξ : Noise d P) : ξ.SimpleField 0 :=
  ⟨⟨measurable_const, measurable_const⟩, finite_range_const, ∅,
    MeasurableSet.empty, by simp, fun _ _ => rfl⟩

theorem SimpleField.add (hS : ξ.SimpleField S) (hT : ξ.SimpleField T) :
    ξ.SimpleField (S+T) := by
  simpa only [zero_sub, sub_neg_eq_add] using hS.sub ((ξ.simpleField_zero).sub hT)

theorem isIntegral_zero (ξ : Noise d P) : ξ.IsIntegral 0 0 := by
  let _ := ξ.isProbability
  refine ⟨ξ.simpleField_zero.admissible, ?_⟩
  have h : ξ.approx 0 = (fun _ : ℕ => (0 : Ω → ℝ)) := by
    funext n ω
    simp [approx,drift,above,χ]
  rw [h]
  exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (ae_of_all _ fun _ => tendsto_const_nhds)

theorem IsIntegral.add (hI : ξ.IsIntegral S I) (hJ : ξ.IsIntegral T J)
    (hS : ξ.Predictable S) (hT : ξ.Predictable T) : ξ.IsIntegral (S+T) (I+J) := by
  have h₀ := ξ.simpleField_zero.1
  simpa only [zero_sub, sub_neg_eq_add] using
    ξ.linear hS (h₀.sub hT) hI (ξ.linear h₀ hT ξ.isIntegral_zero hJ)

theorem IsIntegral.int_smul (hI : ξ.IsIntegral S I) (hS : ξ.Predictable S) (n : ℤ) :
    ξ.IsIntegral ((n:ℝ) • S) ((n:ℝ) • I) := by
  induction n using Int.induction_on with
  | zero => simpa using ξ.isIntegral_zero
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, add_smul, add_smul, one_smul, one_smul]
    exact ih.add hI (hS.smul _) hS
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, sub_smul, sub_smul, one_smul, one_smul]
    exact ξ.linear (hS.smul _) hS ih hI

/-- Existence only on finite-valued inputs with finite support in space-time. -/
def SimpleExistence (ξ : Noise d P) : Prop :=
  ∀ F : Field d Ω, ξ.SimpleField F → ∃ X, ξ.IsIntegral F X

/-- The continuity statement used in the passage from rational to real scalars. -/
def SimpleContinuityInput (ξ : Noise d P) : Prop :=
  ∀ {F : ℕ → Field d Ω} {I : ℕ → Ω → ℝ},
    (∀ j, ξ.Predictable (F j)) → (∀ j, ξ.IsIntegral (F j) (I j)) →
    (∀ᵐ ω ∂P, Tendsto (fun j => ∫⁻ y, ξ.characteristic (F j (y,ω)) ∂base d) atTop (𝓝 0)) →
      TendstoInMeasure P I atTop (fun _ => 0)

theorem SimpleField.isIntegral_rat_smul (hS : ξ.SimpleField S) (hI : ξ.IsIntegral S I)
    (hex : ξ.SimpleExistence) (q : ℚ) : ξ.IsIntegral ((q:ℝ) • S) ((q:ℝ) • I) := by
  obtain ⟨J,hJ⟩ := hex _ (hS.smul (q:ℝ))
  have h₁ := hJ.int_smul (hS.smul (q:ℝ)).1 (q.den:ℤ)
  have h₂ := hI.int_smul hS.1 q.num
  have hn : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq : (q.den:ℝ) * (q:ℝ) = (q.num:ℝ) := by
    rw [Rat.cast_def, mul_div_cancel₀ _ hn]
  rw [Int.cast_natCast, smul_smul, hq] at h₁
  have he := tendstoInMeasure_ae_unique h₁.2 h₂.2
  refine ⟨hJ.1, hJ.2.congr (fun _ => EventuallyEq.rfl) ?_⟩
  filter_upwards [he] with ω hω
  simp only [Pi.smul_apply, smul_eq_mul] at hω ⊢
  exact mul_left_cancel₀ hn (by rw [← mul_assoc, hq, hω])

private theorem rational_scalars (c : ℝ) :
    ∃ q : ℕ → ℚ, (∀ j, |c - (q j : ℝ)| ≤ 1) ∧
      Tendsto (fun j => (q j : ℝ)) atTop (𝓝 c) := by
  choose q hq using fun j : ℕ => exists_rat_btwn
    (show c < c + 1 / ((j:ℝ)+1) by exact lt_add_of_pos_right _ (by positivity))
  refine ⟨q, fun j => ?_, ?_⟩
  · have hb : (1:ℝ) / ((j:ℝ)+1) ≤ 1 := div_le_self zero_le_one (by simp)
    rw [abs_of_nonpos (sub_nonpos.mpr (hq j).1.le)]
    linarith [(hq j).2]
  · have ht : Tendsto (fun j : ℕ => c + 1 / ((j:ℝ)+1)) atTop (𝓝 c) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := c)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun j => (hq j).1.le) (fun j => (hq j).2.le)

/-- For real scaling the error is bounded pointwise by the original field.
Convergence in probability and a subsequence identify the limiting variable. -/
theorem SimpleField.isIntegral_smul (hS : ξ.SimpleField S) (hI : ξ.IsIntegral S I)
    (hex : ξ.SimpleExistence) (hc : ξ.SimpleContinuityInput) (c : ℝ) :
    ξ.IsIntegral (c • S) (c • I) := by
  obtain ⟨J,hJ⟩ := hex _ (hS.smul c)
  obtain ⟨q,hq,ht⟩ := rational_scalars c
  let F := fun j => c • S - (q j:ℝ) • S
  let X := fun j => J - (q j:ℝ) • I
  have hp (j : ℕ) : ξ.Predictable (F j) := (hS.1.smul c).sub (hS.1.smul _)
  have hi (j : ℕ) : ξ.IsIntegral (F j) (X j) :=
    ξ.linear (hS.1.smul c) (hS.1.smul _) hJ (hS.isIntegral_rat_smul hI hex (q j))
  have hb (j : ℕ) (z : ST d × Ω) : |F j z| ≤ |S z| := by
    simp only [F, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hq j)
  have hl (z : ST d × Ω) : Tendsto (fun j => F j z) atTop (𝓝 0) := by
    simpa only [F,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_self] using
      (tendsto_const_nhds (x := c*S z)).sub (ht.mul_const (S z))
  have h := hc hp hi (ξ.characteristic_dct hS.1 hI.1 hp hb hl)
  obtain ⟨ns,hns,ha⟩ := h.exists_seq_tendsto_ae
  refine ⟨hJ.1, hJ.2.congr (fun _ => EventuallyEq.rfl) ?_⟩
  filter_upwards [ha] with ω hω
  have hx : Tendsto (fun j => X (ns j) ω) atTop (𝓝 (J ω - c * I ω)) :=
    tendsto_const_nhds.sub ((ht.comp hns.tendsto_atTop).mul_const (I ω))
  exact sub_eq_zero.mp (tendsto_nhds_unique hx hω)

variable {ι : Type*}

/-- A finite sum of simple fields still has finite range and finite support. -/
theorem simpleField_finsetSum (ξ : Noise d P) (s : Finset ι) {U : ι → Field d Ω}
    (hU : ∀ i ∈ s, ξ.SimpleField (U i)) : ξ.SimpleField (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ξ.simpleField_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hU i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hU j (Finset.mem_insert_of_mem hj)))

theorem isIntegral_finsetSum (ξ : Noise d P) (s : Finset ι)
    {U : ι → Field d Ω} {X : ι → Ω → ℝ}
    (hU : ∀ i ∈ s, ξ.SimpleField (U i)) (hX : ∀ i ∈ s, ξ.IsIntegral (U i) (X i)) :
    ξ.IsIntegral (∑ i ∈ s, U i) (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ξ.isIntegral_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hU' : ∀ j ∈ s, ξ.SimpleField (U j) :=
      fun j hj => hU j (Finset.mem_insert_of_mem hj)
    exact (hX i (Finset.mem_insert_self _ _)).add
      (ih hU' (fun j hj => hX j (Finset.mem_insert_of_mem hj)))
      (hU i (Finset.mem_insert_self _ _)).1 (ξ.simpleField_finsetSum s hU').1

theorem isIntegral_weighted_sum (ξ : Noise d P) (hex : ξ.SimpleExistence)
    (hc : ξ.SimpleContinuityInput) (s : Finset ι) (c : ι → ℝ)
    {U : ι → Field d Ω} {X : ι → Ω → ℝ}
    (hU : ∀ i ∈ s, ξ.SimpleField (U i)) (hX : ∀ i ∈ s, ξ.IsIntegral (U i) (X i)) :
    ξ.IsIntegral (∑ i ∈ s, c i • U i) (∑ i ∈ s, c i • X i) :=
  ξ.isIntegral_finsetSum s (fun i hi => (hU i hi).smul (c i))
    (fun i hi => (hU i hi).isIntegral_smul (hX i hi) hex hc (c i))

/-- The integral of a simple sum of indicators depends only on the field.
The sets may overlap. -/
theorem isIntegral_indicator_sum (ξ : Noise d P) (hex : ξ.SimpleExistence)
    (hc : ξ.SimpleContinuityInput) (s : Finset ι) (c : ι → ℝ)
    (B : ι → Set (ST d × Ω)) {X : ι → Ω → ℝ}
    (hB : ∀ i ∈ s, ξ.SimpleField ((B i).indicator 1))
    (hX : ∀ i ∈ s, ξ.IsIntegral ((B i).indicator 1) (X i)) :
    ξ.IsIntegral (∑ i ∈ s, c i • (B i).indicator (1 : Field d Ω)) (∑ i ∈ s, c i • X i) :=
  ξ.isIntegral_weighted_sum hex hc s c hB hX

/-- The zero level is left out, since it may have infinite space-time measure. -/
def SimpleField.nonzeroValues (hS : ξ.SimpleField S) : Finset ℝ :=
  hS.2.1.toFinset.erase 0

theorem SimpleField.indicator_fiber (hS : ξ.SimpleField S) {r : ℝ} (hr : r ≠ 0) :
    ξ.SimpleField ((S ⁻¹' {r}).indicator 1) := by
  let g := ({r} : Set ℝ).indicator (1 : ℝ → ℝ)
  have he : (S ⁻¹' {r}).indicator (1 : Field d Ω) = g ∘ S := by
    funext z
    simp only [g, indicator, Function.comp_apply, mem_preimage, Pi.one_apply]
  have hg : Measurable g := measurable_const.indicator (measurableSet_singleton r)
  rw [he]
  obtain ⟨hs,rf,D,hD,hf,hz⟩ := hS
  refine ⟨hs.comp hg, ?_, D, hD, hf, ?_⟩
  · rw [Set.range_comp]
    exact rf.image g
  · intro z h
    simp [g, hz z h, Ne.symm hr]

theorem SimpleField.sum_fibers (hS : ξ.SimpleField S) :
    (∑ r ∈ hS.nonzeroValues, r • (S ⁻¹' {r}).indicator (1 : Field d Ω)) = S := by
  funext z
  rw [Finset.sum_apply]
  by_cases hz : S z = 0
  · rw [hz]
    apply Finset.sum_eq_zero
    intro r hr
    have hn := (Finset.mem_erase.mp hr).1
    simp [hz, Ne.symm hn]
  · have hm : S z ∈ hS.nonzeroValues :=
      Finset.mem_erase.mpr ⟨hz, hS.2.1.mem_toFinset.mpr (mem_range_self _)⟩
    rw [Finset.sum_eq_single_of_mem (S z) hm]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]

/-- Integrating a simple field amounts to summing the integrals of the
indicators of its nonzero level sets, weighted by their values. -/
theorem SimpleField.isIntegral_fibers (hS : ξ.SimpleField S)
    (hex : ξ.SimpleExistence) (hc : ξ.SimpleContinuityInput) {X : ℝ → Ω → ℝ}
    (hX : ∀ r ∈ hS.nonzeroValues, ξ.IsIntegral ((S ⁻¹' {r}).indicator 1) (X r)) :
    ξ.IsIntegral S (∑ r ∈ hS.nonzeroValues, r • X r) := by
  have hi := ξ.isIntegral_indicator_sum hex hc hS.nonzeroValues id (fun r => S ⁻¹' {r})
    (fun _ hr => hS.indicator_fiber (Finset.mem_erase.mp hr).1) hX
  simpa only [id_eq, hS.sum_fibers] using hi

end LevyIntegration.Noise
