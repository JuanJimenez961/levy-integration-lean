module

public import LevyIntegration.Rules.Operator
public import LevyIntegration.Calculus.Laws

@[expose] public section

/-! # From local simple tests to the stochastic calculus interface -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

/-- A simple test which vanishes for all space-time points on an event
integrates to zero there. The event need not belong to the initial filtration. -/
def Local (D : ξ.SimpleRule) : Prop :=
  ∀ S : Field d Ω, ξ.SimpleField S → ∀ I, D.value S I → ∀ A : Set Ω, MeasurableSet A →
    (∀ ω ∈ A, ∀ y, S (y,ω) = 0) → I =ᵐ[P.restrict A] 0

theorem Extension.local_zero (hi : D.Extension H I) (hd : D.OrderContinuousOnSimple)
    (hl : D.Local) (hp : ξ.Predictable H) {A : Set Ω} (ha : MeasurableSet A)
    (hz : ∀ ω ∈ A, ∀ y, H (y,ω) = 0) : I =ᵐ[P.restrict A] 0 := by
  obtain ⟨S,hs,hb,he,ht⟩ := ξ.simple_dominated hp
  choose X hx using fun n => D.exists_value _ (hs n)
  have h n : X n =ᵐ[P.restrict A] 0 := by
    refine hl _ (hs n) _ (hx n) A ha fun ω hω y => ?_
    simpa only [hz ω hω y,abs_zero,abs_nonpos_iff] using hb n (y,ω)
  obtain ⟨φ,_,hu⟩ := (hi.tendsto hp hs hx
    (hi.integrable.approximation hd hp hs he ht)).exists_seq_tendsto_ae
  filter_upwards [ae_restrict_of_ae hu,ae_all_iff.mpr h] with ω hw hv
  exact tendsto_nhds_unique hw (tendsto_const_nhds.congr (fun n => (hv (φ n)).symm))

theorem Extension.locality (hi : D.Extension H I) (hj : D.Extension G J)
    (hd : D.OrderContinuousOnSimple) (hl : D.Local) (hp : ξ.Predictable H)
    (hg : ξ.Predictable G) {A : Set Ω} (ha : MeasurableSet A)
    (he : ∀ ω ∈ A, ∀ y, H (y,ω) = G (y,ω)) : I =ᵐ[P.restrict A] J := by
  have h := (hi.sub hj hd hp hg).local_zero hd hl (hp.sub hg) ha
    (fun ω hω y => sub_eq_zero.mpr (he ω hω y))
  exact h.mono fun _ hω => sub_eq_zero.mp hω

/-- The predictable domain together with the extended value. -/
def Integral (D : ξ.SimpleRule) (H : Field d Ω) (I : Ω → ℝ) :=
  ξ.Predictable H ∧ D.Extension H I

theorem laws (hd : D.OrderContinuousOnSimple) (hl : D.Local)
    (hb : ∀ {H G : Field d Ω}, ξ.Predictable H → ξ.Predictable G →
      D.DaniellIntegrable H → PathDominated P G H → D.DaniellIntegrable G) :
    ξ.IntegralLaws D.Integral where
  predictable hi := hi.1
  measurable hi := hi.2.aemeasurable
  congr hi he := ⟨hi.1,hi.2.congr he⟩
  zero := ⟨ξ.simpleField_zero.1,D.extension_zero⟩
  add hi hj := ⟨hi.1.add hj.1,hi.2.add hj.2 hd hi.1 hj.1⟩
  sub hi hj := ⟨hi.1.sub hj.1,hi.2.sub hj.2 hd hi.1 hj.1⟩
  smul hi a := ⟨hi.1.smul a,hi.2.smul hd hi.1 a⟩
  locality hi hj _ ha he := hi.2.locality hj.2 hd hl hi.1 hj.1 ha he
  dominated hi hg h := by
    obtain ⟨J,hj⟩ := (hb hi.1 hg hi.2.integrable h).exists_extension hg
    exact ⟨J,hg,hj⟩
  limit := by
    intro H G I J F K hi hj hk he ht
    refine hi.2.tendsto_of_mean hd hi.1 (fun n => (hk n).1) (fun n => (hk n).2)
      (hj.2.integrable.dominated hd hj.1 (fun n => (hk n).1.sub hi.1) (fun n z => ?_) ?_)
    · rw [Pi.sub_apply,abs_sub_comm]
      exact he n z
    · intro z
      simpa only [Pi.sub_apply,sub_self] using (ht z).sub (tendsto_const_nhds (x := H z))

end SimpleRule
end LevyIntegration.Noise
