module

public import LevyIntegration.KernelFubini.Sample

@[expose] public section

/-! # Fubini for bounded parameter-dependent multipliers -/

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
variable {w : α → ℝ} [SFinite ρ]

theorem fubini_of_compensated_norms (hp : ξ.JointPredictable V) (hw : Integrable w ρ)
    (hb : ∀ a q, |V a q| ≤ |w a|) (ha : B.Admissible 1)
    (hs : ∀ a, MemLp (uncurry (scaleMark (V a) (clipped B.K))) 2 (P.prod ξ.intensity))
    (hn : Integrable (fun a =>
      (eLpNorm (uncurry (scaleMark (V a) (clipped B.K))) 2 (P.prod ξ.intensity)).toReal) ρ) :
    HasFubini ρ P B.IsIntegral V := by
  have hm' := B.mark_pred.clipped
  obtain ⟨hD,hd⟩ := hp.drift_fubini B.drift_pred (drift_prod hp hw hb ha)
  obtain ⟨M,hM,hm,im,_,hf,hi⟩ := compensated_fubini (hp.scaleMark hm') hs hn
  obtain ⟨_,ht,he⟩ := B.admissible_one.mp ha
  obtain ⟨L,hL,hl,il,heq⟩ := sample_exchange hp hw hb (B.mark_pred.truncate 0)
    ((B.mark_pred.retained_integrable ht).mono fun _ h => h 0)
  obtain ⟨Z,hZ,hz,iz,hg⟩ := B.W.fubini_of_envelope (hp.mul_left B.diffusion_pred) hw
    B.diffusion_pred he (by
      intro a q
      rw [Pi.mul_apply,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _))
  let D := fun a ω => ∫ y, B.b (y,ω) * V a (y,ω) ∂base d
  let I := fun a ω => D a ω + L a ω + M a ω + Z a ω
  refine ⟨I,((hD.add hL).add hM).add hZ,fun a => ?_,?_,?_⟩
  · have hq := hm'.scaleMark (hp.section_predictable a)
    apply (integral_of_bounded (hp.section_predictable a) (hb a) ha
      ((hm a).localCompensated hq (hq.square_finite (hs a))) (hz a)).congr
    filter_upwards [hl a] with ω hω
    simp only [I,D,hω]
  · filter_upwards [hd,il,im,iz] with ω h₁ h₂ h₃ h₄ using ((h₁.1.add h₂).add h₃).add h₄
  let K := fun p => ∫ a, V a p ∂ρ
  rw [integral_scaleMark] at hi
  rw [integral_mul_field] at hg
  have h₁ : MemLp (uncurry (scaleMark K (clipped B.K))) 2 (P.prod ξ.intensity) := by
    unfold K
    rw [← integral_scaleMark]
    exact hf
  have hq := hm'.scaleMark (hp.integral (ρ := ρ))
  apply (integral_of_bounded hp.integral (integral_bound hp hw hb) ha
    (hi.localCompensated hq (hq.square_finite h₁)) hg).congr
  filter_upwards [hd,il,im,iz,heq] with ω hω hL' hM' hZ' he
  have hd' : Integrable (fun a => D a ω) ρ := hω.1
  have ed : (∫ a, D a ω ∂ρ) = ∫ y, B.b (y,ω) * K (y,ω) ∂base d := hω.2.2
  have hdl : Integrable (fun a => D a ω + L a ω) ρ := hd'.add hL'
  have hdlm : Integrable (fun a => D a ω + L a ω + M a ω) ρ := hdl.add hM'
  unfold I
  rw [integral_add hdlm hZ',integral_add hdl hM',
    integral_add hd' hL',ed,he]

/-- No moment assumption on either noise component is imposed on the unit
integrand. The large jump term is integrated against each sample. -/
theorem fubini_of_bounded (hp : ξ.JointPredictable V) (hw : Integrable w ρ)
    (hb : ∀ a q, |V a q| ≤ |w a|) (ha : B.Admissible 1) :
    HasFubini ρ P B.IsIntegral V := by
  have := ξ.isProbability
  let R := clipped B.K
  have hr : ξ.RealPredictable R := B.mark_pred.clipped
  let S n := ξ.markRegion markSquare R n
  let A (n : ℕ) := {ω | ξ.markMass markSquare R ω ≤ n}
  let U n a := (S n).indicator (V a)
  have hs n : ξ.PredictableRegion (S n) := hr.markRegion markSquare_meas markSquare_zero n
  have hu n : ξ.JointPredictable (U n) := hp.restrict (hs n)
  refine B.laws.local_fubini_field (cost := B.rate) (fun h => h.admissible)
    (fun h => B.exists_integral h) hp (A := A) (V := U)
    (fun n => measurableSet_le (hr.markMass markSquare_meas) measurable_const) ?_ ?_ ?_
  · filter_upwards [clipped_finite (B.admissible_one.mp ha).2.1] with ω hω
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hω
    exact (eventually_ge_atTop n).mono fun _ h => hn.le.trans (Nat.cast_le.mpr h)
  · intro n ω h a y
    have hm : ξ.markMass markSquare R ω ≤ n := h
    rw [hr.mass_eq markSquare_meas] at hm
    have hy : (y,ω) ∈ S n := (lintegral_mono' Measure.restrict_le_self le_rfl).trans hm
    exact indicator_of_mem hy _
  intro n
  have hq := hr.markClip markSquare_meas markSquare_zero n
  have h₂ := hq.square_iff.mp (hr.markClip_finite markSquare_meas markSquare_zero n)
  have h := l2_envelope hw h₂ ((hu n).scaleMark hr).measurable (by
    rintro a ⟨ω,z⟩
    change |U n a (z.1,ω) * R ω z| ≤ |w a| * |ξ.markClip markSquare R n ω z|
    by_cases hz : (z.1,ω) ∈ S n
    · rw [abs_mul,show U n a (z.1,ω) = V a (z.1,ω) from indicator_of_mem hz _,
        show ξ.markClip markSquare R n ω z = R ω z from indicator_of_mem
          (show z ∈ {x : Mark d | (x.1,ω) ∈ S n} from hz) _]
      exact mul_le_mul_of_nonneg_right (hb a _) (abs_nonneg _)
    rw [show U n a (z.1,ω) = 0 from indicator_of_notMem hz _,zero_mul,abs_zero]
    positivity)
  exact fubini_of_compensated_norms (hu n) hw
    (fun a q => (abs_indicator_le _ _ _).trans (hb a q)) ha h.1 h.2

end KernelModel
end LevyIntegration.Noise
