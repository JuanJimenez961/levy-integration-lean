module

public import LevyIntegration.Color.Extension
public import LevyIntegration.Gaussian.Complete

@[expose] public section

/-!
# An exact approximation criterion for signed integrable kernels

The energy criterion contains no stochastic integrals. A predictable choice of
the better pointwise approximation combines two independent simple sequences.
The Daniell extension exists even when a Bochner convolution has not been given.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

/-- Take the pointwise closer of two simple approximants. -/
theorem Predictable.closer (hp : ξ.Predictable H) {S T : Field d Ω}
    (hs : ξ.SimpleField S) (ht : ξ.SimpleField T) :
    ∃ F, ξ.SimpleField F ∧ (∀ z, |H z - F z| ≤ |H z - S z|) ∧
      ∀ z, |H z - F z| ≤ |H z - T z| := by
  let F := fun z => if |H z - S z| ≤ |H z - T z| then S z else T z
  have hm := (hp.sub hs.1).abs
  have hn := (hp.sub ht.1).abs
  obtain ⟨D,hd,mD,hD⟩ := hs.2.2
  obtain ⟨E,he,mE,hE⟩ := ht.2.2
  refine ⟨F,⟨⟨Measurable.ite (measurableSet_le hm.measurable hn.measurable)
    hs.1.measurable ht.1.measurable,Measurable.ite (measurableSet_le hm.predictable hn.predictable)
    hs.1.predictable ht.1.predictable⟩,(hs.2.1.union ht.2.1).subset ?_,
    D ∪ E,hd.union he,ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨mD,mE⟩)
      (measure_union_le D E),?_⟩,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    unfold F
    split
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_range_self _)
  · intro z hz
    simp only [F,hD z (fun h => hz (.inl h)),hE z (fun h => hz (.inr h)),ite_self]
  · intro z
    unfold F
    split
    · exact le_rfl
    · exact le_of_not_ge ‹_›
  · intro z
    unfold F
    split
    · assumption
    · exact le_rfl

namespace GaussianWhite

/-- Completion in capped energy after taking the supremum over original tests.
The filtration, probability measure and kernel determine this condition. -/
def TestedIntegrable (ξ : Noise d P) (κ : Space d → ℝ) (H : Field d Ω) : Prop :=
  ∃ S : ℕ → Field d Ω, (∀ n, ξ.SimpleField (S n)) ∧
    Tendsto (fun n => testedEnergy ξ κ (H-S n)) atTop (𝓝 0)

theorem tested_mono (ξ : Noise d P) (κ : Space d → ℝ) (hb : ∀ z, |G z| ≤ |H z|) :
    testedEnergy ξ κ G ≤ testedEnergy ξ κ H :=
  iSup_le fun _ => iSup_le fun hs => iSup_le fun h =>
    cap_le_tested κ hs fun z => (h z).trans (hb z)

theorem colored_integrable_iff_tested (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) :
    (W.coloredRule a hk hκ).DaniellIntegrable H ↔
      ξ.admissible (a • H) ∧ TestedIntegrable ξ κ H := by
  constructor
  · intro hi
    refine ⟨jump_admissible_of_integrable hk hκ hp hi,?_⟩
    obtain ⟨S,hs,ht⟩ := hi
    exact ⟨S,hs,((W.colored_approximation_iff a hk hκ hp hs).mp ht).2⟩
  rintro ⟨ha,T,ht,hl⟩
  obtain ⟨S,hs,_,hb,hw⟩ := ξ.simple_dominated hp
  choose F hf h1 h2 using fun n => hp.closer (hs n) (ht n)
  refine ⟨F,hf,?_⟩
  simp only [fun n => (W.coloredRule a hk hκ).outerMean_eq (hp.sub (hf n).1)]
  refine (W.colored_mean_tendsto_iff a hk hκ (fun n => H-F n)).mpr ⟨?_,?_⟩
  · have h0 (z) : Tendsto (fun n => H z - S n z) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := H z)).sub (hw z)
    have hj : Tendsto (fun n => ξ.daniellMean (a • (H-S n))) atTop (𝓝 0) := by
      refine dominated_mean_limit (hp.smul a) ha (fun n z => ?_) (fun z => ?_)
      · simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,abs_mul]
        exact mul_le_mul_of_nonneg_left (hb n z) (abs_nonneg _)
      · simpa only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_zero] using (h0 z).const_mul a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hj
      (fun _ => bot_le) (fun n => ξ.daniellMean_mono (fun z => ?_))
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 n z) (abs_nonneg _)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => bot_le) (fun n => tested_mono ξ κ (h2 n))

theorem signed_original_criterion (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) :
    (∃ I, (W.coloredRule a hk hκ).Extension H I) ↔
      ξ.admissible (a • H) ∧ TestedIntegrable ξ κ H :=
  ((W.coloredRule a hk hκ).daniell_integrable_iff hp).symm.trans
    (W.colored_integrable_iff_tested a hk hκ hp)

theorem signed_original_iff (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) (hc : Convolvable κ H P) :
    (W.coloredRule a hk hκ).Extension H I ↔
      TestedIntegrable ξ κ H ∧ W.PairIntegral (a • H) (color κ H) I := by
  rw [W.colored_extension_iff a hk hκ hp hc,W.colored_integrable_iff_tested a hk hκ hp]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.finite.1,h.1⟩,h.2⟩⟩

theorem tested_integrable_iff_absolute (hk : Measurable κ) (hκ : Integrable κ)
    (hn : ∀ x, 0 ≤ κ x) (hp : ξ.Predictable H) :
    TestedIntegrable ξ κ H ↔ ∀ᵐ ω ∂P, absoluteEnergy κ H ω ≠ ∞ := by
  constructor
  · rintro ⟨F,hf,ht⟩
    simp only [fun n => tested_eq_absolute hk hκ hn (hp.sub (hf n).1)] at ht
    have h := ge_of_tendsto' ht fun n => infinite_absolute_le_capped hk hκ hp (hf n)
    simpa only [ae_iff,ne_eq,not_not] using nonpos_iff_eq_zero.mp h
  intro he
  obtain ⟨F,hf,_,hb,ht⟩ := ξ.simple_dominated hp
  exact ⟨F,hf,testedEnergy_dominated hk hp he (fun n => (hp.sub (hf n).1).measurable) hb
    (fun z => by simpa using (tendsto_const_nhds (x := H z)).sub (ht z))⟩

end GaussianWhite
end LevyIntegration.Noise
