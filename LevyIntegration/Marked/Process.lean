module

public import LevyIntegration.Marked.Algebra
public import LevyIntegration.Process.Sum

@[expose] public section

/-! # Càdlàg local compensated integrals for general predictable marks -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

def LocalMarkEnergy (ξ : Noise d P) (R : MarkField d Ω) : Prop :=
  ∀ t, ∀ᵐ ω ∂P, ξ.markMass markSquare (markUpTo t R) ω ≠ ∞

theorem markMass_upTo_le (ξ : Noise d P) (R : MarkField d Ω)
    (hz : w 0 = 0) (ω : Ω) (t : ℝ≥0) :
    ξ.markMass w (markUpTo t R) ω ≤ ξ.markMass w R ω := by
  refine lintegral_mono fun a => ?_
  simp only [markUpTo,indicator]
  split <;> simp [hz]

theorem RealPredictable.markClip_before (hr : ξ.RealPredictable R)
    (hw : Measurable w) (hz : w 0 = 0) (h : ξ.markMass w (Noise.markUpTo t R) ω ≤ n)
    (a : Mark d) (ha : markTime a ∈ Ioc 0 (t:ℝ)) :
    ξ.markClip w R n ω a = R ω a := by
  rw [← hr.past_markDensity hw hz] at h
  have hb := (past_mono_time _ _ (show a.1.1 ≤ (t:ℝ) from ha.2)).trans h
  exact indicator_of_mem (show a ∈ {u : Mark d | (u.1,ω) ∈ ξ.markRegion w R n} from hb) (R ω)

theorem rightContinuous_agree_until {b : ℝ≥0}
    (he : ∀ t ≤ b, X t =ᵐ[P] Y t)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hd : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ b, X t ω = Y t ω := by
  have hu (t) : X (capTime t b) =ᵐ[P] Y (capTime t b) :=
    he _ (WithTop.coe_le_coe.mp (by rw [capTime_coe]; exact min_le_right _ _))
  have h := rightContinuous_ae_eq (X := fun t => X (capTime t b)) (Y := fun t => Y (capTime t b))
    hu (hc.mono fun _ h => rightContinuous_capTime h b)
    (hd.mono fun _ h => rightContinuous_capTime h b)
  filter_upwards [h] with ω hω
  intro t ht
  have hf : capTime t b = t :=
    WithTop.coe_eq_coe.mp (by rw [capTime_coe,min_eq_left (WithTop.coe_le_coe.mpr ht)])
  simpa only [hf] using hω t

theorem RealPredictable.markClip_consistent (hr : ξ.RealPredictable R)
    (hs : ξ.RealPredictable S)
    (h2 : (∫⁻ ω, ξ.markMass markSquare R ω ∂P) ≠ ∞)
    (h3 : (∫⁻ ω, ξ.markMass markSquare S ω ∂P) ≠ ∞)
    (hx : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (X t))
    (hy : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t S) (Y t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hd : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    {E : Set Ω} (hm : MeasurableSet E) (b : ℝ≥0)
    (he : ∀ ω ∈ E, ∀ a, markTime a ∈ Ioc 0 (b:ℝ) → R ω a = S ω a) :
    ∀ᵐ ω ∂P, ω ∈ E → ∀ t ≤ b, X t ω = Y t ω := by
  apply (ae_restrict_iff' hm).mp
  refine rightContinuous_agree_until ?_
    (ae_restrict_of_ae (hc.mono fun _ h => h.isRightContinuous))
    (ae_restrict_of_ae (hd.mono fun _ h => h.isRightContinuous))
  intro t ht
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae
    (hr.marked_locality hs h2 h3 hx hy t)] with ω hω h
  exact h fun a ha => he ω hω a ⟨ha.1,ha.2.trans (NNReal.coe_le_coe.mpr ht)⟩

theorem IsLocalMarkedIntegral.value (hx : ξ.IsLocalMarkedIntegral R X) (t : ℝ≥0) :
    ξ.LocalCompensated (markUpTo t R) (X t) := by
  obtain ⟨hp,_,_,U,Y,hu,hf,hy,_,_,he⟩ := hx
  have hY n := (hy n t).localCompensated ((hu n).markUpTo t) (markUpTo_second t (hf n))
  have eq : ∀ᵐ ω ∂P, ∃ n, markUpTo t R ω = markUpTo t (U n) ω ∧ X t ω = Y n t ω := by
    filter_upwards [he] with ω h
    obtain ⟨n,hn,hx⟩ := (h t).exists
    refine ⟨n,?_,(hx t le_rfl).symm⟩
    funext a
    by_cases ha : markTime a ∈ Ioc 0 (t:ℝ)
    · simp [markUpTo,ha,hn a ha]
    · simp [markUpTo,ha]
  have hs : ∀ᵐ ω ∂P, ξ.markMass markSquare (markUpTo t R) ω ≠ ∞ := by
    filter_upwards [eq,ae_all_iff.mpr fun n => (hY n).finite] with ω h hω
    obtain ⟨n,hn,_⟩ := h
    simpa only [markMass,hn] using hω n
  obtain ⟨I,hi⟩ := (hp.markUpTo t).exists_localCompensated hs
  refine hi.congr ?_
  filter_upwards [eq,ae_all_iff.mpr fun n => hi.agree (hY n)] with ω h hω
  obtain ⟨n,hn,he⟩ := h
  exact (hω n hn).trans he.symm

end LevyIntegration.Noise
