module

public import LevyIntegration.Calculus.Domination

@[expose] public section

/-! # Common rules for scalar integration

Each set of rules below is proved for the constructed integral. This lets
the proof with predictable coefficients work for the Gaussian, jump and
mixed models without adding any coupling or moment hypotheses.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {I J : Ω → ℝ} {R : Field d Ω → (Ω → ℝ) → Prop}

structure IntegralLaws (ξ : Noise d P) (R : Field d Ω → (Ω → ℝ) → Prop) : Prop where
  predictable : ∀ {H I}, R H I → ξ.Predictable H
  measurable : ∀ {H I}, R H I → AEMeasurable I P
  congr : ∀ {H I J}, R H I → I =ᵐ[P] J → R H J
  zero : R 0 0
  add : ∀ {H G I J}, R H I → R G J → R (H+G) (I+J)
  sub : ∀ {H G I J}, R H I → R G J → R (H-G) (I-J)
  smul : ∀ {H I}, R H I → ∀ c : ℝ, R (c • H) (c • I)
  locality : ∀ {H G I J}, R H I → R G J → ∀ {A : Set Ω}, MeasurableSet A →
    (∀ ω ∈ A, ∀ y, H (y,ω) = G (y,ω)) → I =ᵐ[P.restrict A] J
  dominated : ∀ {H G I}, R H I → ξ.Predictable G → PathDominated P G H → ∃ J, R G J
  limit : ∀ {H G I J} {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ},
    R H I → R G J → (∀ n, R (F n) (K n)) → (∀ n z, |H z - F n z| ≤ |G z|) →
    (∀ z, Tendsto (fun n => F n z) atTop (𝓝 (H z))) → TendstoInMeasure P K atTop I

def jumpIntegral (ξ : Noise d P) (H : Field d Ω) (I : Ω → ℝ) :=
  ξ.Predictable H ∧ ξ.IsIntegral H I

theorem jump_laws (ξ : Noise d P) : ξ.IntegralLaws ξ.jumpIntegral where
  predictable h := h.1
  measurable h := h.2.aemeasurable h.1
  congr h he := ⟨h.1,h.2.1,h.2.2.congr_right he⟩
  zero := ⟨ξ.simpleField_zero.1,ξ.isIntegral_zero⟩
  add h g := ⟨h.1.add g.1,h.2.add g.2 h.1 g.1⟩
  sub h g := ⟨h.1.sub g.1,ξ.linear h.1 g.1 h.2 g.2⟩
  smul h c := ⟨h.1.smul c,h.2.smul h.1 c⟩
  locality h g _ ha he := h.2.locality g.2 ha he
  dominated h hg hb := by
    obtain ⟨J,hj⟩ := integral_exists hg (h.2.1.of_pathDominated h.1 hb)
    exact ⟨J,hg,hj⟩
  limit h g k hb ht := h.2.tendsto_of_dominated h.1 g.1 g.2.1
    (fun n => (k n).1) (fun n => (k n).2) hb ht

theorem GaussianWhite.laws (W : ξ.GaussianWhite) : ξ.IntegralLaws W.LocalIntegral where
  predictable h := h.predictable
  measurable h := h.aemeasurable
  congr h he := h.congr he
  zero := W.integral_zero.localIntegral
  add h g := h.add g
  sub h g := h.sub g
  smul h c := h.smul c
  locality h g _ ha he := by
    apply (ae_restrict_iff' ha).mpr
    filter_upwards [h.locality g] with ω hω
    exact fun hw => hω (ae_of_all _ (he ω hw))
  dominated h hg hb := W.exists_local hg (h.of_pathDominated hb)
  limit h g k hb ht := h.tendsto_of_dominated k g.predictable g.finite hb ht

theorem MixedBasis.laws (B : ξ.MixedBasis) : ξ.IntegralLaws B.IsIntegral where
  predictable h := h.predictable
  measurable h := h.aemeasurable
  congr h he := h.congr he
  zero := B.integral_zero
  add h g := h.add g
  sub h g := h.sub g
  smul h c := h.smul c
  locality h g _ ha he := h.locality g ha he
  dominated h hg hb := B.exists_integral hg (h.admissible.of_pathDominated h.predictable hg hb)
  limit h g k hb ht := h.tendsto_of_dominated k g.predictable g.admissible hb ht

theorem IntegralLaws.finset_sum (L : ξ.IntegralLaws R) {ι : Type*}
    {F : ι → Field d Ω} {K : ι → Ω → ℝ} (s : Finset ι) (h : ∀ i, R (F i) (K i)) :
    R (∑ i ∈ s, F i) (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact L.add (h i) ih

end LevyIntegration.Noise
