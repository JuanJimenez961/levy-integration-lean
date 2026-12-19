module

public import LevyIntegration.Canonical
public import LevyIntegration.SimpleFields

@[expose] public section

/-!
# Values of a Lévy basis on predictable sets

For an indicator the size cutoff on the transformed jump is just the
ordinary size cutoff on the mark. A deterministic bound on the support
measure lets us use the compensated integral without stopping.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {F : Field d Ω} {B : Set (ST d × Ω)} {I : Ω → ℝ}

/-- Each nonzero level of a simple field has a predictable indicator
supported on the same deterministic set of finite measure. -/
theorem SimpleField.level_indicator (hf : ξ.SimpleField F) {r : ℝ} (hr : r ≠ 0) :
    ξ.SimpleField ({z | F z = r}.indicator (fun _ => (1:ℝ))) := by
  obtain ⟨hp, _, D, hD, hm, hz⟩ := hf
  refine ⟨⟨?_, ?_⟩, ?_, D, hD, hm, ?_⟩
  · exact measurable_const.indicator (measurableSet_eq_fun hp.measurable measurable_const)
  · exact measurable_const.indicator (measurableSet_eq_fun hp.predictable measurable_const)
  · refine ((finite_singleton (1:ℝ)).insert 0).subset ?_
    rintro _ ⟨z,rfl⟩
    by_cases h : F z = r <;> simp [indicator, h]
  · intro z h
    exact indicator_of_notMem (show z ∉ {z | F z = r} from fun he =>
      hr ((show F z = r from he).symm.trans (hz z h))) _

/-- A single deterministic level suffices for all samples of a simple field. -/
theorem SimpleField.exists_full_level (hf : ξ.SimpleField F) :
    ∃ m, ξ.levelEvent F m = Set.univ ∧ ξ.stop F m = F := by
  obtain ⟨_, rf, D, hD, mD, zD⟩ := hf
  let C := rf.toFinset.sup ξ.characteristic
  have hc : C ≠ ∞ := ne_of_lt ((Finset.sup_lt_iff bot_lt_top).mpr
    fun v _ => lt_top_iff_ne_top.mpr (ξ.characteristic_finite v))
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top hc mD)
  have h (ω : Ω) : ξ.mass F ω < m := by
    refine lt_of_le_of_lt ?_ hm
    rw [← lintegral_indicator_const hD C]
    apply lintegral_mono
    intro y
    dsimp only
    by_cases hy : y ∈ D
    · rw [indicator_of_mem hy]
      exact Finset.le_sup (rf.mem_toFinset.mpr (mem_range_self (y,ω)))
    · rw [indicator_of_notMem hy, zD (y,ω) hy, ξ.characteristic_zero]
  refine ⟨m, eq_univ_of_forall h, ?_⟩
  funext z
  exact (stopped_eq_of_mass_lt (ξ := ξ) (H := F) (n := m) (h z.2) z.1).symm

/-- The full-level Lévy–Itô decomposition for simple integrands. -/
theorem SimpleField.integral_iff_compensated (hf : ξ.SimpleField F) :
    ξ.IsIntegral F I ↔ ∃ Z, ξ.CompensatedL2 (fun ω a => χ (jump F ω a)) Z ∧
      I =ᵐ[P] ξ.largeDrift F + Z := by
  obtain ⟨m, hm, hs⟩ := hf.exists_full_level
  have hsmall : ξ.small F m = fun ω a => χ (jump F ω a) := by unfold small; rw [hs]
  constructor
  · intro h
    have hZ := ((integral_iff_canonical hf.1).mp h).2 m
    rwa [hsmall, hm, Measure.restrict_univ] at hZ
  · rintro ⟨Z,hZ,he⟩
    rw [← hsmall] at hZ
    have h := local_limit hf.1 hf.admissible m hZ
    rw [hm, Measure.restrict_univ] at h
    exact ⟨hf.admissible, h.congr_right he.symm⟩

/-- Lévy basis value on a predictable set. The marks of absolute size
at most one are compensated. Larger marks are summed directly. -/
def BasisValue (ξ : Noise d P) (B : Set (ST d × Ω)) (I : Ω → ℝ) : Prop :=
  let H := B.indicator (fun _ => (1:ℝ))
  ∃ Z : Ω → ℝ, ξ.CompensatedL2 (fun ω a => H (a.1,ω) *
    (if |a.2| ≤ 1 then a.2 else 0)) Z ∧
    ∀ᵐ ω ∂P, I ω = ξ.b * (∫ y, H (y,ω) ∂base d) +
      (∫ a, H (a.1,ω) * (if 1 < |a.2| then a.2 else 0) ∂ξ.N ω) + Z ω

theorem basis_iff_integral (hB : ξ.SimpleField (B.indicator (fun _ => (1:ℝ)))) :
    ξ.BasisValue B I ↔ ξ.IsIntegral (B.indicator (fun _ => (1:ℝ))) I := by
  let H := B.indicator (fun _ => (1:ℝ))
  have hd (z : ST d × Ω) : ξ.drift (H z) = ξ.b * H z := by
    by_cases h : z ∈ B
    · simp [H, indicator_of_mem h, drift]
    · simp [H, indicator_of_notMem h, drift, show χ 0 = 0 by simp [χ]]
  have hs (ω : Ω) (a : Mark d) : χ (jump H ω a) =
      H (a.1,ω) * (if |a.2| ≤ 1 then a.2 else 0) := by
    by_cases h : (a.1,ω) ∈ B <;> simp [H, jump, χ, h]
  have hl (ω : Ω) (a : Mark d) : above 0 (jump H ω a) =
      H (a.1,ω) * (if 1 < |a.2| then a.2 else 0) := by
    by_cases h : (a.1,ω) ∈ B <;> simp [H, jump, above, h]
  change ξ.BasisValue B I ↔ ξ.IsIntegral H I
  rw [SimpleField.integral_iff_compensated (F := H) hB]
  unfold largeDrift
  simp_rw [hs, hd, integral_const_mul, hl]
  rfl

end LevyIntegration.Noise
