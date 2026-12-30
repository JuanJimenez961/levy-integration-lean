module

public import LevyIntegration.Marked.Sample
public import LevyIntegration.Process.MarkedKernel
public import LevyIntegration.Variance.Exact

@[expose] public section

/-! # Compensated integration with pathwise square-integrable marks -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

/-- Full-space compensated integral, constructed by retaining marks above a
vanishing threshold. Only the pathwise energy needs to be finite. -/
structure LocalCompensated (ξ : Noise d P) (R : MarkField d Ω) (I : Ω → ℝ) : Prop where
  predictable : ξ.RealPredictable R
  finite : ∀ᵐ ω ∂P, ξ.markMass markSquare R ω ≠ ∞
  measurable : AEMeasurable I P
  limit : TendstoInMeasure P (fun n => ξ.centered (retain R n)) atTop I

theorem CompensatedL2.localCompensated (hi : ξ.CompensatedL2 R I)
    (hr : ξ.RealPredictable R) (hf : (∫⁻ ω, ξ.markMass markSquare R ω ∂P) ≠ ∞) :
    ξ.LocalCompensated R I :=
  ⟨hr,hr.finite_path (p := 2) hf,hi.1,hi.converges hr hf⟩

theorem LocalCompensated.unique (hi : ξ.LocalCompensated R I) (hj : ξ.LocalCompensated R J) :
    I =ᵐ[P] J := tendstoInMeasure_ae_unique hi.limit hj.limit

theorem LocalCompensated.congr (hi : ξ.LocalCompensated R I) (h : I =ᵐ[P] J) :
    ξ.LocalCompensated R J :=
  ⟨hi.predictable,hi.finite,hi.measurable.congr h,hi.limit.congr_right h⟩

theorem LocalCompensated.agree (hi : ξ.LocalCompensated R I) (hj : ξ.LocalCompensated S J) :
    ∀ᵐ ω ∂P, R ω = S ω → I ω = J ω := by
  obtain ⟨k,hk,hu⟩ := hi.limit.exists_seq_tendsto_ae
  obtain ⟨l,hl,hv⟩ := (hj.limit.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hu,hv] with ω h₁ h₂
  intro he
  apply tendsto_nhds_unique_of_eventuallyEq (h₁.comp hl.tendsto_atTop) h₂
  exact Eventually.of_forall fun i => by simp only [comp_apply,centered,retain,he]

theorem cutSquare_le (x : ℝ) : cutSquare x ≤ markSquare x :=
  ENNReal.rpow_le_rpow (min_le_right _ _) (by norm_num)

theorem RealPredictable.exists_localCompensated (hr : ξ.RealPredictable R)
    (hf : ∀ᵐ ω ∂P, ξ.markMass markSquare R ω ≠ ∞) :
    ∃ I, ξ.LocalCompensated R I := by
  let _ := ξ.isProbability
  let E := fun n : ℕ => {ω | ξ.markMass markSquare R ω ≤ n}
  have hm (n) : MeasurableSet (E n) :=
    measurableSet_le (hr.markMass markSquare_meas) measurable_const
  have hc : ∀ᵐ ω ∂P, ∃ n, ω ∈ E n := hf.mono fun ω h => by
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt h
    exact ⟨n,hn.le⟩
  have hs := hr.retained_integrable (hf.mono fun _ h =>
    ne_top_of_le_ne_top h (lintegral_mono fun _ => cutSquare_le _))
  have ha (j) : AEMeasurable (ξ.centered (retain R j)) P :=
    ((hr.truncate j).sample_meas (hs.mono fun _ h => h j)).sub
      ((hr.truncate j).measurable.stronglyMeasurable.integral_prod_right
        (ν := ξ.intensity)).measurable.aemeasurable
  suffices h : ∀ n, ∃ I, TendstoInMeasure (P.restrict (E n))
      (fun j => ξ.centered (retain R j)) atTop I by
    obtain ⟨I,hI,hl⟩ := patch_limit hm hc ha h
    exact ⟨I,hr,hf,hI,hl⟩
  intro n
  have hp := hr.markClip markSquare_meas markSquare_zero n
  have h2 := hr.markClip_finite markSquare_meas markSquare_zero n
  obtain ⟨I,hi⟩ := exists_compensated hp h2
  have h := hi.converges hp h2
  have hu : TendstoInMeasure (P.restrict (E n))
      (fun j => ξ.centered (retain (ξ.markClip markSquare R n) j)) atTop I :=
    fun ε hε => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => bot_le) (fun _ => Measure.restrict_le_self _)
  refine ⟨I,hu.congr_left fun j => ?_⟩
  filter_upwards [ae_restrict_mem (hm n)] with ω hω
  simp only [centered,retain,hr.markClip_eq markSquare_meas
    (show ξ.markMass markSquare R ω ≤ n from hω)]

end LevyIntegration.Noise
