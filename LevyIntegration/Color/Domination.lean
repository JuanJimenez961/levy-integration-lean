module

public import LevyIntegration.Color.Identification
public import LevyIntegration.Calculus.Domination

@[expose] public section

/-! # Pathwise domination on the signed original-field domain -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

variable {F : ℕ → Field d Ω}

/-- The index from which the entire space-time field vanishes may depend on
the sample. No measurability of that index is needed. -/
theorem tested_eventually_zero (ξ : Noise d P) (hk : Measurable κ)
    (hz : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ y, F n (y,ω) = 0) :
    Tendsto (fun n => testedEnergy ξ κ (F n)) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hex (n : ℕ) : ∃ S, ξ.SimpleField S ∧ (∀ z, |S z| ≤ |F n z|) ∧
      (ε < testedEnergy ξ κ (F n) → ε < capEnergy (color κ S) P) := by
    by_cases h : ε < testedEnergy ξ κ (F n)
    · simp only [testedEnergy,lt_iSup_iff] at h
      obtain ⟨S,hs,hb,ht⟩ := h
      exact ⟨S,hs,hb,fun _ => ht⟩
    · exact ⟨0,ξ.simpleField_zero,fun z => by simp,fun h' => (h h').elim⟩
  choose S hs hb he using hex
  have ht : Tendsto (fun n => capEnergy (color κ (S n)) P) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := P)]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun n => measurable_const.min (measurable_pathEnergy ((hs n).1.color hk)))
      (fun _ => ae_of_all _ fun _ => min_le_left _ _) (by simp) ?_
    filter_upwards [hz] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    have hu (y) : S n (y,ω) = 0 := by simpa only [hn,abs_zero,abs_nonpos_iff] using hb n (y,ω)
    simp [pathEnergy,energyDensity,color,spatial,hu]
  filter_upwards [ht.eventually_le_const hε] with n hn
  exact le_of_not_gt fun h => (he n h).not_ge hn

theorem tested_of_pathDominated (W : ξ.GaussianWhite) (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (hg : ξ.Predictable G) (hi : TestedIntegrable ξ κ H)
    (hb : PathDominated P G H) : TestedIntegrable ξ κ G := by
  let D := W.coloredRule 0 hk hκ
  let F := fun n : ℕ => SimpleRule.clip G ((n:ℝ) • H)
  have hf n : ξ.Predictable (F n) := SimpleRule.predictable_clip hg (hp.smul _)
  have hd := W.colored_order_continuous 0 hk hκ
  have hh := (W.pure_integrable_iff_tested hk hκ hp).mpr hi
  have hu n : D.DaniellIntegrable (F n) := (hh.smul hd hp (n:ℝ)).mono hd
    (hp.smul _) (hf n) (fun z => (SimpleRule.clip_le _ _ z).1)
  apply (W.pure_integrable_iff_tested hk hκ hg).mp
  refine hd.closed hg hf hu ((W.colored_mean_zero_iff hk hκ _).mpr (tested_eventually_zero ξ hk ?_))
  filter_upwards [hb.nat] with ω hω
  obtain ⟨n,hn⟩ := hω
  filter_upwards [eventually_ge_atTop n] with j hj
  intro y
  have he : |G (y,ω)| ≤ |((j:ℝ) • H) (y,ω)| := by
    refine (hn y).trans ?_
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (abs_nonneg _)
  simp only [F,Pi.sub_apply,SimpleRule.clip,min_eq_left (abs_le.mp he).2,
    max_eq_right (abs_le.mp he).1,sub_self]

theorem colored_of_pathDominated (W : ξ.GaussianWhite) (a : ℝ)
    (hk : Measurable κ) (hκ : Integrable κ) (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (hi : (W.coloredRule a hk hκ).DaniellIntegrable H) (hb : PathDominated P G H) :
    (W.coloredRule a hk hκ).DaniellIntegrable G := by
  obtain ⟨hj,ht⟩ := (W.colored_integrable_iff_tested a hk hκ hp).mp hi
  exact (W.colored_integrable_iff_tested a hk hκ hg).mpr
    ⟨hj.of_pathDominated (hp.smul a) (hb.smul a),W.tested_of_pathDominated hk hκ hp hg ht hb⟩

end GaussianWhite
end LevyIntegration.Noise
