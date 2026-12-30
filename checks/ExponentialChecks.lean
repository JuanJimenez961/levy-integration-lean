import LevyIntegration.DoleansDade
open MeasureTheory Set Filter Real TopologicalSpace LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}

theorem audit_joint {R : MarkField d Ω} (hR : ξ.RealPredictable R)
    (hn : ∀ ω a, 0 ≤ R ω a)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t)) ∧
      Martingale M ξ.F P ∧ Adapted ξ.F (ξ.ddProcess R M) ∧
      ξ.SolvesDD R (ξ.ddProcess R M) ∧
      (∀ Y, ξ.SolvesDD R Y → ∀ᵐ ω ∂P, ∀ t, Y t ω = ξ.ddProcess R M t ω) ∧
      ∀ᵐ ω ∂P, let X := fun t => M t ω
               let Y := fun t => ξ.ddProcess R M t ω
               IsCadlag X ∧ IsCadlag Y ∧ Y 0 = 1 ∧
               Monotone (fun t => ξ.ddClock R t ω) ∧
               ∀ t : ℝ≥0, 0 < Y t ∧
                 Summable (fun s => |ddFactor (pathJump X t s) - 1|) ∧
                 Y t = exp (X t) * ∏' s, ddFactor (pathJump X t s) ∧
                 (0 < t → Y t = Function.leftLim Y t * (1 + (X t - Function.leftLim X t))) := by
  obtain ⟨M,hm,hma,ha,hp⟩ := hR.exists_doleansDade_process hn hf
  have hc : ∀ᵐ ω ∂P, IsCadlag (fun t => M t ω) := hp.mono fun _ h => h.1
  have had : Adapted ξ.F M := fun t => (hma.1 t).measurable
  exact ⟨M,hm,hma,ha,hR.doleansDade_equation hn hf hm had hc,
    fun _ hy => hy.unique hR hn hf hm had hc,hp⟩

theorem audit_indicator (ξ : Noise d P) {S : Set (Mark d)} (hs : MeasurableSet S)
    (hf : ξ.intensity S ≠ ∞) :
    ∃ Y, ξ.SolvesDD (fun _ => S.indicator (fun _ => 1)) Y := by
  let _ := ξ.isProbability
  let R : MarkField d Ω := fun _ => S.indicator (fun _ => 1)
  have hm : Measurable (S.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hs
  have hp : ξ.RealPredictable R := by
    refine ⟨hm.comp measurable_snd,?_⟩
    let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
    have ht : Measurable (fun z : (ℝ≥0 × Ω) × Space d => (z.1.1 : ℝ)) :=
      measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
    rw [← BorelSpace.measurable_eq (α := ℝ), ← BorelSpace.measurable_eq (α := Space d)]
    exact hm.comp (((ht.prodMk measurable_snd).comp measurable_fst).prodMk measurable_snd)
  have hn : ∀ ω a, 0 ≤ R ω a := fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ := by
    have he (ω : Ω) : (fun a => ‖R ω a‖ₑ ^ (2:ℝ)) = S.indicator (fun _ => 1) := by
      funext a
      by_cases h : a ∈ S <;> simp [R,h]
    simp_rw [he,lintegral_indicator hs]
    simpa using hf
  obtain ⟨M,_,_,hs,_⟩ := hp.exists_unique_doleansDade hn h2
  exact ⟨_,hs⟩

#print axioms audit_joint
#print axioms audit_indicator
#print axioms IsLocalMarkedIntegral.unique
#print axioms SolvesDD.unique
#print axioms RealPredictable.exists_unique_doleansDade
#print axioms RealPredictable.exists_signed_product
#print axioms ddFactor_signed

open ProbabilityTheory
def smoke (d : ℕ) : Noise d (Measure.dirac ()) where
  isProbability := inferInstance
  ν := 0
  b := 0
  sigmaFinite := inferInstance
  noZero := by simp
  levy := by simp [jumpMoment]
  F := ⊤
  complete := ⟨fun _ _ _ => Set.to_countable _ |>.measurableSet⟩
  rightContinuous := ⟨le_top⟩
  N := fun _ => 0
  measurable := measurable_const
  positiveTimes := ae_of_all _ fun _ => by simp
  adapted := fun _ _ _ _ => measurable_const
  future := by
    intro s A ha n B hm hd htime hf k
    by_cases h : ∀ i, k i = 0
    · simp [h,poissonMeasure_singleton]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      have he : {ω : Unit | ∀ j, (0 : Measure (Mark d)) (B j) = (k j : ℝ≥0∞)} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq,notMem_empty,iff_false]
        exact fun h => hi (by simpa using (h i).symm)
      rw [he,inter_empty,measure_empty,Finset.prod_eq_zero (Finset.mem_univ i)]
      · simp
      · simp [poissonMeasure_singleton,hi]
theorem smoke_example : ∃ Y, (smoke 1).SolvesDD (fun _ _ => 1) Y := by
  simpa using audit_indicator (smoke 1) MeasurableSet.univ (by simp [Noise.intensity, smoke])
#print axioms smoke_example

example : (∏' _ : Unit, ddFactor (-1)) = 0 := by
  exact (ddFactor_signed (u := fun _ : Unit => -1) (hasSum_fintype _).summable).2.2.mpr ⟨(),rfl⟩
example : (∏' _ : Unit, ddFactor (-2)) < 0 := by
  rw [tprod_fintype]
  simp [ddFactor]
  nlinarith [Real.exp_pos 2]
end LevyIntegration.Noise
