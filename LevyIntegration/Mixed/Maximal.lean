module

public import LevyIntegration.Mixed.Process

@[expose] public section

/-! # Uniform approximation for the mixed integral process -/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.MixedBasis

open GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {B : ξ.MixedBasis} {H G : Field d Ω} {I J : Ω → ℝ}
variable {X Y : ℝ≥0 → Ω → ℝ}

theorem IsProcess.zero (hx : B.IsProcess H X) : X 0 =ᵐ[P] 0 := by
  have he : upTo 0 H = 0 := by
    ext z
    simp [upTo,indicator,show ∀ x : ℝ, ¬(0 < x ∧ x ≤ 0) from
      fun _ h => not_lt_of_ge h.2 h.1]
  have h := hx.value 0
  rw [he] at h
  exact h.unique B.integral_zero

theorem IsProcess.sub (hx : B.IsProcess H X) (hy : B.IsProcess G Y) :
    B.IsProcess (H-G) (X-Y) := by
  refine ⟨hx.predictable.sub hy.predictable,fun t => ?_⟩
  rw [show upTo t (H-G) = upTo t H - upTo t G from by
    funext z
    simp only [upTo,indicator,Pi.sub_apply]
    split <;> simp]
  exact (hx.value t).sub (hy.value t)

theorem IsProcess.add (hx : B.IsProcess H X) (hy : B.IsProcess G Y) :
    B.IsProcess (H+G) (X+Y) := by
  refine ⟨hx.predictable.add hy.predictable,fun t => ?_⟩
  rw [show upTo t (H+G) = upTo t H + upTo t G from by
    funext z
    simp only [upTo,indicator,Pi.add_apply]
    split <;> simp]
  exact (hx.value t).add (hy.value t)

theorem IsProcess.smul (hx : B.IsProcess H X) (c : ℝ) :
    B.IsProcess (c • H) (c • X) := by
  refine ⟨hx.predictable.smul c,fun t => ?_⟩
  have he : upTo t (c • H) = c • upTo t H := by
    funext z
    simp only [upTo,indicator,Pi.smul_apply]
    split <;> simp
  rw [he]
  exact (hx.value t).smul c

theorem IsProcess.maximal (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    P {ω | ∃ t : ℝ≥0, t < n ∧ ε < |X t ω|} ≤
      B.rule.mean (upTo n H) / min 1 (ENNReal.ofReal ε) := by
  refine maximal_of_capped (ξ := ξ) hx.adapted hr n he fun τ hτ => ?_
  have hi := (hx.stopped hτ hr).value n
  exact ⟨hi.aemeasurable,hi.mean_bound.trans (B.rule.mean_mono (upTo_stopAt_le τ H n))⟩

theorem IsProcess.ucp {F : ℕ → Field d Ω} {Z : ℕ → ℝ≥0 → Ω → ℝ}
    (hx : B.IsProcess H X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hz : ∀ k, B.IsProcess (F k) (Z k))
    (hs : ∀ k, ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z k t ω))
    (n : ℕ) (hm : Tendsto (fun k => B.rule.mean (upTo n (H-F k))) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun k => P {ω | ∃ t : ℝ≥0, t < n ∧ ε < |Z k t ω - X t ω|}) atTop (𝓝 0) := by
  have hd := lt_min (show (0:ℝ≥0∞) < 1 from zero_lt_one) (ENNReal.ofReal_pos.mpr he)
  have hl := ENNReal.Tendsto.mul_const hm (b := (min 1 (ENNReal.ofReal ε))⁻¹)
    (.inr (ENNReal.inv_ne_top.mpr hd.ne'))
  rw [zero_mul] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
    (fun k => ?_)
  have hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => (X - Z k) t ω) := by
    filter_upwards [hr,hs k] with ω h1 h2
    exact fun t => (h1 t).sub (h2 t)
  simpa only [div_eq_mul_inv,Pi.sub_apply,abs_sub_comm (Z k _ _) (X _ _)] using
    (hx.sub (hz k)).maximal hc n he


/-- Pointwise convergence with an admissible envelope on each horizon
implies uniform convergence on compact intervals in probability. -/
theorem IsProcess.ucp_of_dominated {F : ℕ → Field d Ω} {Z : ℕ → ℝ≥0 → Ω → ℝ}
    (hx : B.IsProcess H X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hz : ∀ k, B.IsProcess (F k) (Z k))
    (hs : ∀ k, ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z k t ω))
    (hg : ξ.Predictable G) (ha : B.LocallyAdmissible G)
    (hb : ∀ k z, |H z - F k z| ≤ |G z|)
    (ht : ∀ z, Tendsto (fun k => F k z) atTop (𝓝 (H z))) (T : ℝ≥0)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun k => P {ω | ∃ t : ℝ≥0, t ≤ T ∧ ε < |Z k t ω - X t ω|}) atTop (𝓝 0) := by
  obtain ⟨n,hn⟩ := exists_nat_gt T
  have hm : Tendsto (fun k => B.rule.mean (upTo n (H-F k))) atTop (𝓝 0) := by
    refine B.dominated_mean (hg.upTo n) (ha n)
      (fun k => (hx.sub (hz k)).predictable.upTo n) ?_ ?_
    · intro k z
      simp only [upTo,indicator,Pi.sub_apply]
      split
      · exact hb k z
      · exact le_rfl
    · intro z
      by_cases h : 0 < z.1.1 ∧ z.1.1 ≤ ((n:ℝ≥0):ℝ)
      · simp only [upTo,indicator,mem_ofPred_eq,h,Pi.sub_apply]
        simpa using ((tendsto_const_nhds (x := H z)).sub (ht z))
      · simp only [upTo,indicator,mem_ofPred_eq,h,ite_false]
        exact tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hx.ucp hr hz hs n hm he) (fun _ => bot_le) (fun _ => measure_mono ?_)
  rintro ω ⟨t,h1,h2⟩
  exact ⟨t,h1.trans_lt hn,h2⟩

end LevyIntegration.Noise.MixedBasis
