module

public import LevyIntegration.Fubini.Budget

@[expose] public section

/-! # Verifying the stochastic Fubini conditions by predictable domination -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

variable {r : ℝ → ℝ} {K : Field d Ω} {w : α → ℝ} {B : ξ.MixedBasis}

omit m ma in
private theorem mark_bound (hb : ∀ a p, |H a p| ≤ |w a| * |K p|) (s : ℝ → ℝ)
    (a : α) (p : Ω × Mark d) :
    |uncurry (markWith s (H a)) p| ≤ |w a| * |uncurry (markWith s K) p| := by
  simp only [uncurry,markWith,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _)

omit ma m in
private theorem real_bound (hb : ∀ a p, |H a p| ≤ |w a| * |K p|) (c : ℝ)
    (a : α) (p : ST d × Ω) : |c * H a p| ≤ |w a| * |c * K p| := by
  rw [abs_mul,abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)

theorem JumpFubini.of_envelope (hp : ξ.JointPredictable H)
    (hw : Integrable w ρ) (hb : ∀ a p, |H a p| ≤ |w a| * |K p|)
    (hr : Measurable r) (hc : Integrable (fun z => r z - χ z) ξ.ν)
    (hd : ∀ᵐ ω ∂P, Integrable (fun y => ξ.changedDrift r * K (y,ω)) (base d))
    (hm : MemLp (uncurry (markWith r K)) 2 (P.prod ξ.intensity))
    (hl : Integrable (uncurry (markWith (id-r) K)) (P.prod ξ.intensity)) :
    ξ.JumpFubini ρ H r := by
  have := ξ.isProbability
  have hs := l2_envelope hw hm (hp.markWith hr).measurable (mark_bound hb r)
  have hu := l1_envelope hw hl (hp.markWith (measurable_id.sub hr)).measurable
    (mark_bound hb (id-r))
  have hv ω (hω : Integrable (fun y => ξ.changedDrift r * K (y,ω)) (base d)) :=
    l1_envelope (H := fun a y => ξ.changedDrift r * H a (y,ω)) hw hω
      (measurable_const.mul (hp.measurable.comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))))
      (fun a y => real_bound hb _ a (y,ω))
  exact ⟨hr,hc,fun a => hd.mono fun ω hω => (hv ω hω).1 a,
    hd.mono fun ω hω => (hv ω hω).2,hs.1,hs.2,hu.1,hu.2⟩

theorem MixedBasis.FubiniConditions.of_envelope (hp : ξ.JointPredictable H)
    (hw : Integrable w ρ) (hb : ∀ a p, |H a p| ≤ |w a| * |K p|)
    (hr : Measurable r) (hc : Integrable (fun z => r z - χ z) ξ.ν)
    (hd : ∀ᵐ ω ∂P, Integrable (fun y => ξ.changedDrift r * K (y,ω)) (base d))
    (hm : MemLp (uncurry (markWith r K)) 2 (P.prod ξ.intensity))
    (hl : Integrable (uncurry (markWith (id-r) K)) (P.prod ξ.intensity))
    (hg : MemLp (B.σ • K) 2 ((base d).prod P)) :
    B.FubiniConditions ρ H r := by
  have := ξ.isProbability
  have hu := l2_envelope hw hg (hp.smul B.σ).measurable (real_bound hb B.σ)
  exact ⟨JumpFubini.of_envelope hp hw hb hr hc hd hm hl,hu.1,hu.2⟩

private theorem envelopes (hp : ξ.JointPredictable H) (hw : Integrable w ρ)
    (hk : ξ.Predictable K) (hb : ∀ a p, |H a p| ≤ |w a| * |K p|)
    (hr : Measurable r) (hc : Integrable (fun z => r z - χ z) ξ.ν)
    (hd : ∀ᵐ ω ∂P, Integrable (fun y => ξ.changedDrift r * K (y,ω)) (base d))
    {σ : ℝ} (hf : ∀ᵐ ω ∂P, (∫⁻ y, ξ.fubiniDensity σ r (K (y,ω)) ∂base d) ≠ ∞) :
    ∃ V : ℕ → α → Field d Ω, ∃ A : ℕ → Set Ω,
      (∀ n, MeasurableSet (A n)) ∧ (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n) ∧
      (∀ n, ∀ ω ∈ A n, ∀ a y, V n a (y,ω) = H a (y,ω)) ∧
      (∀ n, ξ.JointPredictable (V n)) ∧
      ∀ n, ξ.JumpFubini ρ (V n) r ∧ (∀ a, MemLp (σ • V n a) 2 ((base d).prod P)) ∧
        Integrable (fun a => (eLpNorm (σ • V n a) 2 ((base d).prod P)).toReal) ρ := by
  have := ξ.isProbability
  obtain ⟨S,A,hs,hm,ha,he,hf'⟩ := density_localization hk (ξ.measurable_fubiniDensity σ hr)
    (ξ.fubiniDensity_zero σ r) hf
  let V n a := (S n).indicator (H a)
  have hv (n) : ξ.JointPredictable (V n) := hp.restrict (hs n)
  refine ⟨V,A,hm,ha,fun n ω h a y => indicator_of_mem (he n ω h y) _,hv,fun n => ?_⟩
  obtain ⟨hg,hu,hl⟩ := fubiniDensity_moments ((hs n).indicator hk) hr (hf' n)
  have hbound : ∀ a p, |V n a p| ≤ |w a| * |(S n).indicator K p| := by
    intro a p
    by_cases h : p ∈ S n <;> simp [V,h,hb]
  have hD : ∀ᵐ ω ∂P, Integrable (fun y => ξ.changedDrift r * (S n).indicator K (y,ω))
      (base d) := by
    filter_upwards [hd] with ω hω
    have h := hω.indicator ((hs n).measurable.preimage (measurable_prodMk_right (y := ω)))
    convert h using 1
    funext y
    by_cases h' : (y,ω) ∈ S n <;> simp [h']
  have hz := l2_envelope hw hg ((hv n).smul σ).measurable (real_bound hbound σ)
  exact ⟨JumpFubini.of_envelope (hv n) hw hbound hr hc hD hu hl,hz⟩

variable [SFinite ρ]

/-- A common predictable envelope with pathwise finite drift, compensated
energy and absolute jump mass suffices. There is no expectation bound
on the envelope. -/
theorem jump_fubini_of_envelope (hp : ξ.JointPredictable H) (hw : Integrable w ρ)
    (hk : ξ.Predictable K) (hb : ∀ a p, |H a p| ≤ |w a| * |K p|)
    (hr : Measurable r) (hc : Integrable (fun z => r z - χ z) ξ.ν)
    (hd : ∀ᵐ ω ∂P, Integrable (fun y => ξ.changedDrift r * K (y,ω)) (base d))
    (hf : ∀ᵐ ω ∂P, (∫⁻ y, ξ.fubiniDensity 0 r (K (y,ω)) ∂base d) ≠ ∞) :
    HasFubini ρ P ξ.jumpIntegral H := by
  obtain ⟨V,A,hm,ha,he,hv,hi⟩ := envelopes hp hw hk hb hr hc hd hf
  exact local_jump_fubini hp hm ha he hv (fun n => (hi n).1)

/-- Mixed Fubini under a single almost surely finite predictable envelope,
including zero Gaussian coefficient. -/
theorem MixedBasis.fubini_of_envelope (hp : ξ.JointPredictable H) (hw : Integrable w ρ)
    (hk : ξ.Predictable K) (hb : ∀ a p, |H a p| ≤ |w a| * |K p|)
    (hr : Measurable r) (hc : Integrable (fun z => r z - χ z) ξ.ν)
    (hd : ∀ᵐ ω ∂P, Integrable (fun y => ξ.changedDrift r * K (y,ω)) (base d))
    (hf : ∀ᵐ ω ∂P, (∫⁻ y, ξ.fubiniDensity B.σ r (K (y,ω)) ∂base d) ≠ ∞) :
    HasFubini ρ P B.IsIntegral H := by
  obtain ⟨V,A,hm,ha,he,hv,hi⟩ := envelopes hp hw hk hb hr hc hd hf
  exact local_fubini hp hm ha he hv (fun n => ⟨(hi n).1,(hi n).2.1,(hi n).2.2⟩)

end LevyIntegration.Noise
