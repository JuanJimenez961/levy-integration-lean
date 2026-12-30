module

public import LevyIntegration.Marked.Local

@[expose] public section

/-! # Linearity and compensation on events of finite pathwise energy -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

theorem RealPredictable.square_iff (hr : ξ.RealPredictable R) :
    (∫⁻ ω, ξ.markMass markSquare R ω ∂P) ≠ ∞ ↔
      MemLp (uncurry R) 2 (P.prod ξ.intensity) := by
  have hm := hr.measurable.aestronglyMeasurable (μ := P.prod ξ.intensity)
  rw [← lt_top_iff_ne_top]
  change _ ↔ eLpNorm (uncurry R) 2 (P.prod ξ.intensity) < ∞
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm,
    ENNReal.toReal_ofNat,lintegral_prod _ (hr.measurable.eNorm.pow_const (2:ℝ)).aemeasurable]
  rfl

theorem RealPredictable.square_path_iff (hr : ξ.RealPredictable R) (ω : Ω) :
    ξ.markMass markSquare R ω ≠ ∞ ↔ MemLp (R ω) 2 ξ.intensity := by
  have hm := (hr.path ω).aestronglyMeasurable (μ := ξ.intensity)
  rw [← lt_top_iff_ne_top]
  change _ ↔ eLpNorm (R ω) 2 ξ.intensity < ∞
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm,
    ENNReal.toReal_ofNat]
  rfl

theorem LocalCompensated.sub (hi : ξ.LocalCompensated R I) (hj : ξ.LocalCompensated S J) :
    ξ.LocalCompensated (R-S) (I-J) := by
  have hp := hi.predictable
  have hq := hj.predictable
  have hu : ξ.RealPredictable (R-S) := hp.difference hq
  have hf : ∀ᵐ ω ∂P, ξ.markMass markSquare (R-S) ω ≠ ∞ := by
    filter_upwards [hi.finite,hj.finite] with ω h₁ h₂
    exact (hu.square_path_iff ω).mpr (((hp.square_path_iff ω).mp h₁).sub
      ((hq.square_path_iff ω).mp h₂))
  obtain ⟨K,hk⟩ := hu.exists_localCompensated hf
  apply hk.congr
  have h (n : ℕ) : ∀ᵐ ω ∂P, ξ.markMass markSquare R ω ≤ n →
      ξ.markMass markSquare S ω ≤ n → K ω = (I-J) ω := by
    have hp' := hp.markClip markSquare_meas markSquare_zero n
    have hq' := hq.markClip markSquare_meas markSquare_zero n
    have h₂ := hp.markClip_finite markSquare_meas markSquare_zero n
    have h₃ := hq.markClip_finite markSquare_meas markSquare_zero n
    obtain ⟨L,hl⟩ := exists_compensated hp' h₂
    obtain ⟨M,hm⟩ := exists_compensated hq' h₃
    have hu' : ξ.RealPredictable (ξ.markClip markSquare R n - ξ.markClip markSquare S n) :=
      hp'.difference hq'
    have hL := hp'.square_iff.mp h₂
    have hM := hq'.square_iff.mp h₃
    have hx := (hl.sub hm hp' hq' hL hM).localCompensated hu'
      (hu'.square_iff.mpr (hL.sub hM))
    filter_upwards [hk.agree hx,hi.agree (hl.localCompensated hp' h₂),
      hj.agree (hm.localCompensated hq' h₃)] with ω hsub hI hJ
    intro hR hS
    have e := hp.markClip_eq markSquare_meas hR
    have f := hq.markClip_eq markSquare_meas hS
    simpa only [Pi.sub_apply,hI e.symm,hJ f.symm] using hsub (by simp only [Pi.sub_apply,e,f])
  filter_upwards [ae_all_iff.mpr h,hi.finite,hj.finite] with ω hω hr hs
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ENNReal.add_ne_top.mpr ⟨hr,hs⟩)
  exact hω n (le_self_add.trans hn.le) (le_add_self.trans hn.le)

theorem LocalCompensated.eq_centered (hi : ξ.LocalCompensated R I)
    (hf : ∀ᵐ ω ∂P, ξ.markMass (fun x => ‖x‖ₑ) R ω ≠ ∞) :
    I =ᵐ[P] ξ.centered R := by
  have hp := hi.predictable
  have he (n : ℕ) : ∀ᵐ ω ∂P, ξ.markMass markSquare R ω ≤ n →
      ξ.markMass (fun x => ‖x‖ₑ) R ω ≤ n → I ω = ξ.centered R ω := by
    let A := ξ.markRegion markSquare R n
    let B := ξ.markRegion (fun x => ‖x‖ₑ) R n
    let U := markOn A (markOn B R)
    have ha := hp.markRegion markSquare_meas markSquare_zero n
    have hb := hp.markRegion measurable_id.eNorm eNorm_zero n
    have hu : ξ.RealPredictable U := (hp.markOn hb).markOn ha
    have h₂ : (∫⁻ ω, ξ.markMass markSquare U ω ∂P) ≠ ∞ := by
      refine ne_top_of_le_ne_top (hp.markClip_finite markSquare_meas markSquare_zero n)
        (lintegral_mono fun ω => lintegral_mono fun a => ?_)
      change markSquare (U ω a) ≤ markSquare (markOn A R ω a)
      by_cases ha : (a.1,ω) ∈ A <;> by_cases hb : (a.1,ω) ∈ B <;>
        simp [U,markOn,ha,hb]
    have h₁ : (∫⁻ ω, ξ.markMass (fun x => ‖x‖ₑ) U ω ∂P) ≠ ∞ := by
      refine ne_top_of_le_ne_top (hp.markClip_finite measurable_id.eNorm eNorm_zero n)
        (lintegral_mono fun ω => lintegral_mono fun a => ?_)
      change ‖U ω a‖ₑ ≤ ‖markOn B R ω a‖ₑ
      by_cases ha : (a.1,ω) ∈ A <;> simp [U,markOn,ha]
    obtain ⟨J,hj⟩ := exists_compensated hu h₂
    filter_upwards [hi.agree (hj.localCompensated hu h₂),hj.eq_centered hu h₁] with ω h he
    intro hR hS
    have e : U ω = R ω := by
      have f : markOn B R ω = R ω := hp.markClip_eq measurable_id.eNorm hS
      change {a : Mark d | (a.1,ω) ∈ A}.indicator (markOn B R ω) = _
      rw [f]
      exact hp.markClip_eq markSquare_meas hR
    rw [h e.symm,he]
    simp only [centered,e]
  filter_upwards [ae_all_iff.mpr he,hi.finite,hf] with ω hω hr hs
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ENNReal.add_ne_top.mpr ⟨hr,hs⟩)
  exact hω n (le_self_add.trans hn.le) (le_add_self.trans hn.le)

end LevyIntegration.Noise
