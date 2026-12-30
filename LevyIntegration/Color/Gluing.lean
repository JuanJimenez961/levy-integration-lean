module

public import LevyIntegration.Color.Restriction

@[expose] public section

/-! # A predictable completed transform on the whole half-line -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

private theorem glue_restrictions (W : ξ.GaussianWhite) (hk : Measurable κ) (hκ : Integrable κ)
    {U : ℝ≥0 → Field d Ω} (hu : ∀ t, ColorLimit ξ κ (upTo t H) (U t)) (t : ℝ≥0) :
    U t =ᵐ[(base d).prod P]
      upTo t (fun z => limsup (fun n : ℕ => U n z) atTop) := by
  have he (n : ℕ) : ∀ᵐ z ∂(base d).prod P, t ≤ n → U t z = upTo t (U n) z := by
    by_cases ht : t ≤ n
    · have h := (hu n).upTo W hk hκ t
      rw [upTo_nested ht] at h
      exact ((hu t).unique h hk).mono fun _ hz _ => hz
    · exact ae_of_all _ fun _ h => (ht h).elim
  filter_upwards [ae_all_iff.mpr he] with z hz
  have h : ∀ᶠ n : ℕ in atTop, U t z = upTo t (U n) z := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
    exact hz n hn
  by_cases hy : 0 < z.1.1 ∧ z.1.1 ≤ (t:ℝ)
  · simp only [upTo,indicator,mem_ofPred_eq,hy] at h ⊢
    exact (tendsto_const_nhds.congr' h).limsup_eq.symm
  · obtain ⟨n,hn⟩ := h.exists
    simpa only [upTo,indicator,mem_ofPred_eq,hy,ite_false] using hn

theorem exists_localColorLimit (W : ξ.GaussianWhite) (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (ht : LocallyTested ξ κ H) :
    ∃ G, LocalColorLimit ξ κ H G := by
  choose U hu using fun t => W.exists_colorLimit hk hκ (hp.upTo t) (ht t)
  let G : Field d Ω := fun z => limsup (fun n : ℕ => U n z) atTop
  have hg : ξ.Predictable G :=
    ⟨Measurable.limsup (fun n : ℕ => (hu n).target.measurable),
      Measurable.limsup (fun n : ℕ => (hu n).target.predictable)⟩
  exact ⟨G,hp,hg,fun t => (hu t).congr (hg.upTo t) (glue_restrictions W hk hκ hu t)⟩

theorem LocalColorLimit.unique (hl : LocalColorLimit ξ κ H G) {K : Field d Ω}
    (hr : LocalColorLimit ξ κ H K) (hk : Measurable κ) : G =ᵐ[(base d).prod P] K := by
  let _ := ξ.isProbability
  have ha : ∀ᵐ y ∂base d, 0 < y.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume) measurableSet_Ioi)
  have h (n : ℕ) := (hl.restriction n).unique (hr.restriction n) hk
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,ae_all_iff.mpr h] with z hz he
  obtain ⟨n,hn⟩ := exists_nat_gt z.1.1
  simpa only [upTo,indicator,mem_ofPred_eq,NNReal.coe_natCast,hz,hn.le,and_self,ite_true] using he n

theorem convolvable_upTo (hc : Convolvable κ H P) (t : ℝ≥0) :
    Convolvable κ (upTo t H) P := by
  filter_upwards [hc] with z hz
  by_cases h : 0 < z.1.1 ∧ z.1.1 ≤ (t:ℝ)
  · simpa [upTo,indicator,h] using hz
  · simp [upTo,indicator,h]

theorem localColorLimit_of_convolvable (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (ht : LocallyTested ξ κ H) (hc : Convolvable κ H P) :
    LocalColorLimit ξ κ H (color κ H) := by
  refine ⟨hp,hp.color hk,fun t => ?_⟩
  rw [← color_upTo]
  exact colorLimit_of_convolvable hk hκ (hp.upTo t) (ht t) (convolvable_upTo hc t)

theorem localColorLimit_of_nonneg (hk : Measurable κ) (hκ : Integrable κ)
    (hn : ∀ x, 0 ≤ κ x) (hp : ξ.Predictable H) (ht : LocallyTested ξ κ H) :
    LocalColorLimit ξ κ H (color κ H) := by
  let _ := ξ.isProbability
  refine ⟨hp,hp.color hk,fun t => ?_⟩
  rw [← color_upTo]
  exact colorLimit_of_convolvable hk hκ (hp.upTo t) (ht t)
    (convolvable_of_absolute hk (hp.upTo t).measurable
      ((tested_integrable_iff_absolute hk hκ hn (hp.upTo t)).mp (ht t)))

end GaussianWhite
end LevyIntegration.Noise
