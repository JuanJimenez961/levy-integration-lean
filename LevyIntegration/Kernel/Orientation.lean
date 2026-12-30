module

public import LevyIntegration.Kernel.Separation

@[expose] public section

/-! # A predictable sign test for total drift variation -/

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

def orient (B : ξ.KernelModel) (H : Field d Ω) : Field d Ω :=
  fun z => if 0 ≤ B.drift H z then H z else -H z

theorem orient_abs (B : ξ.KernelModel) (H : Field d Ω) (z : ST d × Ω) :
    |B.orient H z| = |H z| := by unfold orient; split <;> simp

theorem orient_simple (B : ξ.KernelModel) (hs : ξ.SimpleField H) :
    ξ.SimpleField (B.orient H) := by
  obtain ⟨hp,hr,D,hD,hf,hz⟩ := hs
  have hm := B.drift_predictable hp
  refine ⟨⟨?_,?_⟩,?_,D,hD,hf,?_⟩
  · exact Measurable.ite (measurableSet_le measurable_const hm.measurable)
      hp.measurable hp.measurable.neg
  · exact Measurable.ite (measurableSet_le measurable_const hm.predictable)
      hp.predictable hp.predictable.neg
  · refine (hr.union (hr.image (fun x => -x))).subset ?_
    rintro _ ⟨z,rfl⟩
    unfold orient
    split
    · exact Or.inl (mem_range_self _)
    exact Or.inr ⟨_,mem_range_self z,rfl⟩
  · exact fun z h => by simp [orient,hz z h]

theorem driftAt_neg (B : ξ.KernelModel) (q : ST d × Ω) (x : ℝ) :
    B.driftAt q (-x) = -B.driftAt q x := by
  have hc (z) : χ (-z) = -χ z := by unfold χ; simp; split <;> simp
  have he : (fun z => χ (-x * B.K q.2 (q.1,z)) - -x * χ (B.K q.2 (q.1,z))) =
      fun z => -(χ (x * B.K q.2 (q.1,z)) - x * χ (B.K q.2 (q.1,z))) := by
    funext z
    rw [neg_mul,hc,neg_mul]
    ring
  rw [driftAt,driftAt,he,integral_neg,mul_neg,neg_add]

theorem drift_orient (B : ξ.KernelModel) (H : Field d Ω) (z : ST d × Ω) :
    B.drift (B.orient H) z = |B.drift H z| := by
  change B.driftAt z (if 0 ≤ B.drift H z then H z else -H z) = _
  by_cases h : 0 ≤ B.drift H z
  · rw [ite_eq_left h,abs_of_nonneg h]; rfl
  rw [ite_eq_right h,driftAt_neg,abs_of_neg (lt_of_not_ge h)]
  rfl

def driftCap (B : ξ.KernelModel) (H : Field d Ω) :=
  ∫⁻ ω, min 1 (∫⁻ y, ‖B.drift H (y,ω)‖ₑ ∂base d) ∂P

theorem driftCap_eq (B : ξ.KernelModel) (hp : ξ.Predictable H) (ha : B.Admissible H) :
    B.driftCap H = capNorm P (B.driftValue (B.orient H)) := by
  apply lintegral_congr_ae
  filter_upwards [((B.admissible_iff hp).mp ha).1] with ω h
  simp only [driftValue,drift_orient,eNorm_integral_nonneg_eq h.abs (fun _ => abs_nonneg _),
    Real.eNorm_eq_ofReal_abs,abs_abs]

theorem VariationBound.drift {c : ℝ≥0∞} (hv : B.VariationBound (B.orient H) c)
    (hh : ξ.Predictable H) (ha : B.Admissible H) (hp : ξ.Predictable (B.orient H))
    (hb : ∀ I, B.IsIntegral (B.orient H) I → capNorm P I ≤ c) :
    B.driftCap H ≤ c + jumpBound (800*c) + energyBound (100*c) := by
  have ho := ha.mono (G := B.orient H) (fun z => (B.orient_abs H z).le)
  obtain ⟨I,hi⟩ := B.exists_integral hp ho
  obtain ⟨M,Z,hm,hz,he⟩ := hi.split
  have h1 := hb I hi
  have h2 := hm.cap_bound.trans (jumpBound_mono (hv.jump hp ho.locally))
  have h3 := hz.mean_bound.trans ((B.W.mean_le_capped_pathEnergy _).trans
    (energyBound_mono (hv.gaussian hp ho.locally)))
  have hd := SimpleRule.expected_cap_add (hi.measurable.add hm.measurable.neg) (-Z)
  have hj := SimpleRule.expected_cap_add hi.measurable (-M)
  have hc := hd.trans (add_le_add hj le_rfl)
  simp only [Pi.neg_apply,eNorm_neg] at hc
  rw [B.driftCap_eq hh ha]
  refine le_trans (lintegral_mono_ae ?_) (hc.trans (add_le_add (add_le_add h1 h2) h3))
  filter_upwards [he] with ω h
  simp only [Pi.add_apply,Pi.neg_apply,h]
  have e : B.driftValue (B.orient H) ω + M ω + Z ω + -M ω + -Z ω =
      B.driftValue (B.orient H) ω := by abel
  rw [e]

theorem cap_drift (B : ξ.KernelModel) (hw : B.FiniteWindows) (hs : ξ.SimpleField H) :
    B.driftCap H ≤ (B.rule hw).mean H + jumpBound (800 * (B.rule hw).mean H) +
      energyBound (100 * (B.rule hw).mean H) := by
  have hu := B.orient_simple hs
  have hb (z) : |B.orient H z| ≤ |H z| := (B.orient_abs H z).le
  have hv : B.VariationBound (B.orient H) ((B.rule hw).mean H) :=
    fun t ht => (B.variation_of_simple hw hu t ht).trans
      (mul_le_mul' le_rfl ((B.rule hw).mean_mono hb))
  exact hv.drift hs.1 (hw.simple hs) hu.1 (fun _ hi => (B.rule hw).cap_le hu hi hb)

end KernelModel
end LevyIntegration.Noise
